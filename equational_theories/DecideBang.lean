import Lean

/-!
This module defines variants of the `decide` tactic with various hacks to speed up elaboration.
-/

open Lean Elab Tactic Meta

private def preprocessPropToDecide (expectedType : Expr) : TermElabM Expr := do
  let mut expectedType ← instantiateMVars expectedType
  if expectedType.hasFVar then
    expectedType ← zetaReduce expectedType
  if expectedType.hasFVar || expectedType.hasMVar then
    throwError "expected type must not contain free or meta variables{indentExpr expectedType}"
  return expectedType

private def splitConjs (e : Lean.Expr) : Array (Lean.Expr) := Id.run do
  let mut e := e
  let mut r := #[]
  while e.isAppOf `And do
    r := r.push e.appFn!.appArg!
    e := e.appArg!
  r := r.push e
  return r

/--
This is a variant of the `decide` tactic. It does not actually check the proposition at elaboration
time, and just assumes it is true.  This is useful in generated lean code, where we know it will
succeed, and we really just want the check done once, in the kernel.
-/
elab "decide!" : tactic => do
  closeMainGoalUsing `decide fun expectedType _ => do
    let expectedType ← preprocessPropToDecide expectedType
    let expectedTypes := splitConjs expectedType
    let proofs ← expectedTypes.mapM fun expectedType => do
      let d ← mkDecide expectedType
      let d ← instantiateMVars d
      -- Get instance from `d`
      let s := d.appArg!
      let rflPrf ← mkEqRefl (toExpr true)
      return mkApp3 (Lean.mkConst ``of_decide_eq_true) expectedType s rflPrf
    let proof ← proofs.pop.foldrM (mkAppM ``And.intro #[·, ·]) proofs.back!
    return proof

private partial def inferDecideFin (p : Expr) : MetaM Expr := do
  let p ← whnfR p
  match p with
  | .forallE i d b bi =>
    match_expr (← whnfR d) with
    | Fin n =>
      let inst ← withLocalDeclD i d fun x => do
        let body := b.instantiate1 x
        let inst ← inferDecideFin body
        mkLambdaFVars #[x] inst
      return mkApp3 (mkConst ``Nat.decidableForallFin) n (.lam i d b bi) inst
    | _ => throwError "Expected Fin n quantifier"
  | _ =>
    match_expr p with
    | True =>
      return mkConst ``True.intro
    | Not p' =>
      let inst ← inferDecideFin p'
      return mkApp2 (mkConst ``instDecidableNot) p' inst
    | Eq t l r =>
      match_expr (← whnfR t) with
      | Fin n =>
        return mkApp3 (mkConst ``instDecidableEqFin) n l r
      | _ => throwError "Expected Fin n equality"
    | _ => throwError "Unsupported proposition {p}"


/--
Selects the procedure used by `decideFin!`; only intended for benchmarking (see
`scripts/benchmark_decide`). One of:
* `decide-fin` (default): hand-built decidability instances, checked by the kernel;
* `decide`: `decide` on the whole goal;
* `decide-split`: `decide` on each conjunct of the goal separately;
* `native-decide`: `native_decide` on the whole goal;
* `native-decide-split`: `native_decide` on each conjunct of the goal separately.

Set it from the command line with `lean -Dweak.decideFin.backend=<value>`.
-/
register_option decideFin.backend : String := {
  defValue := "decide-fin"
  descr := "procedure used by `decideFin!` \
    (decide-fin, decide, decide-split, native-decide, native-decide-split)"
}

/-- Runs the tactic `tac` on each conjunct of the main goal `p₁ ∧ (p₂ ∧ … ∧ pₙ)`. -/
private def evalOnConjs (tac : Syntax) : TacticM Unit := do
  let mut g ← getMainGoal
  let mut gs := #[]
  repeat
    let ty ← instantiateMVars (← g.getType)
    unless ty.isAppOfArity ``And 2 do break
    let a ← mkFreshExprSyntheticOpaqueMVar ty.appFn!.appArg!
    let b ← mkFreshExprSyntheticOpaqueMVar ty.appArg!
    g.assign (mkApp4 (mkConst ``And.intro) ty.appFn!.appArg! ty.appArg! a b)
    gs := gs.push a.mvarId!
    g := b.mvarId!
  for conj in gs.push g do
    setGoals [conj]
    evalTactic tac
  setGoals []

/-!
Like `decide!`, but only supports goals that are conjunctions of (possibly negations of) goals
of the form `∀ (x … z : Fin n), lhs = rhs`.

Using type class synthesis to infer the decidability instances can be very slow, slower than the
actual proof checking, so this tactic constructs the instances very directly.

The `decideFin.backend` option replaces this procedure by a standard one, for benchmarking.
-/
elab "decideFin!" : tactic => do
  match decideFin.backend.get (← getOptions) with
  | "decide-fin" => pure ()
  | "decide" => evalTactic (← `(tactic| decide)); return
  | "decide-split" => evalOnConjs (← `(tactic| decide)); return
  | "native-decide" => evalTactic (← `(tactic| native_decide)); return
  | "native-decide-split" => evalOnConjs (← `(tactic| native_decide)); return
  | b => throwError "unknown decideFin.backend '{b}'; expected one of decide-fin, decide, \
      decide-split, native-decide, native-decide-split"
  closeMainGoalUsing `decideFin fun expectedType _ => do
    let expectedType ← preprocessPropToDecide expectedType
    let expectedTypes := splitConjs expectedType
    let proofs ← expectedTypes.mapM fun expectedType => do
      let s ← inferDecideFin expectedType
      let rflPrf ← mkEqRefl (toExpr true)
      return mkApp3 (Lean.mkConst ``of_decide_eq_true) expectedType s rflPrf
    let proof ← proofs.pop.foldrM (mkAppM ``And.intro #[·, ·]) proofs.back!
    return proof
