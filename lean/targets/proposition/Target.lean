import Mathlib

open scoped BigOperators

def fernandoKousikTrace {K : Type} [Field K] (q j : ℕ) (x : K) : K :=
  ∑ i ∈ Finset.range j, x ^ (q ^ i)

def fernandoKousikQuestionSixSix {K : Type} [Field K] (e : ℕ) (x : K) : K :=
  let m := e / 2
  let a := fernandoKousikTrace 4 (m - 1) x
  let b := fernandoKousikTrace 4 (e - 1) x
  let c := fernandoKousikTrace 4 (3 * m - 1) x
  let t := fernandoKousikTrace 4 e x
  a ^ 2 + fernandoKousikTrace 4 m x ^ (2 * 4 ^ (e - 1)) + t * c + x * t +
    t * b ^ 2 * a ^ 2 + t * c + t * c ^ 2 * (a ^ 2 + b ^ 2)

def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (e : ℕ),
    2 < e → Even e → Fintype.card K = 4 ^ e →
      Function.Bijective (fernandoKousikQuestionSixSix (K := K) e)
