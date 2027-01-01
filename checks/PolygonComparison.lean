import Std

/- Discrete comparison in the gap argument. The costs here are integers,
   which covers rational costs by clearing a common denominator.
   This file only checks the interpolation, not the input to the gap bound. -/
namespace PolygonComparison
def Cap (n : Nat) (r : Int) (i : Nat) : Int :=
  i * ((n : Int) - i) * r

theorem cap_identity (n : Nat) (r : Int) (i : Nat) :
    2 * Cap n r (i+1) = Cap n r i + Cap n r (i+2) + 2*r := by
  unfold Cap
  push_cast
  grind

theorem compare (n : Nat) (g : Nat → Int) (zero : g 0 ≤ 0) (last : g n ≤ 0)
    (diff : ∀ i, i+2 ≤ n → 2 * g (i+1) ≤ g i + g (i+2))
    (i : Nat) (hi : i ≤ n) : g i ≤ 0 := by
  have up : ∀ j, j < n → 0 < g j → g j < g (j+1) := by
    intro j
    induction j with
    | zero => intro _ pos; omega
    | succ k ih =>
      intro small pos
      have step := diff k (by omega)
      have same : g (k+1+1) = g (k+2) := rfl
      by_cases good : 0 < g k
      · have := ih (by omega) good
        omega
      · omega
  have bound : ∀ m j, j + m = n → g j ≤ 0 := by
    intro m
    induction m with
    | zero =>
      intro j eq
      have : j = n := by omega
      rw [this]
      exact last
    | succ k ih =>
      intro j eq
      have nxt := ih (j+1) (by omega)
      by_cases good : 0 < g j
      · have := up j (by omega) good
        omega
      · omega
  exact bound (n-i) i (by omega)

theorem chord (n : Nat) (d : Nat → Int) (r c : Int)
    (zero : d 0 ≤ c) (last : d n ≤ c)
    (diff : ∀ i, i+2 ≤ n → 2 * d (i+1) ≤ d i + d (i+2) + r)
    (i : Nat) (hi : i ≤ n) :
    2 * (d i - c) ≤ Cap n r i := by
  let g := fun j => 2 * (d j - c) - Cap n r j
  have a : g 0 ≤ 0 := by simp [g, Cap]; omega
  have b : g n ≤ 0 := by simp [g, Cap]; omega
  have h : ∀ k, k+2 ≤ n → 2 * g (k+1) ≤ g k + g (k+2) := by
    intro k hk
    have := cap_identity n r k
    have step := diff k hk
    unfold g
    omega
  have := compare n g a b h i hi
  unfold g at this
  omega
end PolygonComparison

#print axioms PolygonComparison.chord

