import Std

/- Local order inequalities from The valuation weights in the five-term abc inequality.
   This file does not formalise any result on varieties or heights.
   All arguments are integers. Nonnegativity is supplied in the hypotheses. -/
namespace FiveTerm

def weight (x y z : Int) : Int :=
  min x 1 + min y (min (y-x+1) 2) +
  min z (min (z-x+1) (min (z-y+2) 3))

theorem low (x y z : Int) (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ z) :
    min 3 (x+y+z) ≤ weight x y z := by
  unfold weight
  omega

theorem fourth (x y z : Int) (a : 0 ≤ x) (b : x ≤ y) (c : y ≤ z)
    (many : 4 ≤ x+y+z) (two : 0 < y) (different : x ≠ z) :
    4 ≤ weight x y z := by
  unfold weight
  omega

example : weight 0 3 3 = 4 ∧ weight 3 3 3 = 3 := by decide

theorem curves (x y z b : Int) (a : 0 ≤ x) (h : x ≤ y) (i : y ≤ z)
    (j : 1 ≤ b) (k : b ≤ 2) :
    min 1 y + min b z ≤ min (1+b) (weight x y z) := by
  have lt := low x y z a h i
  omega

theorem local_payment (j A m b c E : Int)
    (h : c ≤ j-A + min (b+m) E) :
    0 ≤ j-A+m+b-c ∧ b+m ≤ E + (j-A+m+b-c) := by omega

theorem tangent_vertical (v r W a k : Int)
    (t : a = 1+r) (u : k ≤ a) (l : v ≤ 3+W) :
    v+k ≤ 3+r+W ∨ (v = 3+W ∧ k = a ∧ v+k = 4+r+W) := by omega

theorem tangent_cusp (r s t h : Int) (b : 0 ≤ s)
    (c : 0 ≤ t) (d : h ≤ r+2+s) : h ≤ 2+r+(2*s+t) := by omega

theorem tangent_other (h W : Int) (a : 1 ≤ h) (b : 2*h-3 ≤ W) :
    h ≤ W+2 := by omega

theorem tangent_split (v₁ v₂ s t : Int)
    (h : v₁ ≤ 1+s) (k : v₂ ≤ 2+s+t)
    (l : 0 ≤ t) (e : v₁+v₂ = 3+2*s+t) :
    v₁ = 1+s ∧ v₂ = 2+s+t ∧ v₁ < v₂ := by omega

theorem cone_three (j v u W : Int)
    (a : 0 ≤ j) (d : 0 ≤ W)
    (h : j ≤ u) (k : v+u-3 ≤ W) :
    v-W ≤ min 3 (v+2*j)-j := by omega

theorem cone_one (v W : Int) (a : 0 ≤ v) (b : 0 ≤ W)
    (h : v-2 ≤ W) :
    2*max 0 (v-2) + min 2 v ≤ W+v := by omega

theorem cone_two (v w : Int) (a : 0 ≤ v) (b : 0 ≤ w)
    (h : v-1 ≤ w) :
    max 0 (v-2) + (if 2 ≤ v then 1 else 0) ≤ w := by
  split <;> omega

theorem exceptional_pair (j u v : Int)
    (a : 1 ≤ j) (b : j ≤ u) (c : 0 ≤ v) :
    -(u-1) ≤ j-2*j+min 1 (min 3 (v+2*j)) ∧
    1-(u-1) ≤ j-2*j+min 2 (min 3 (v+2*j)) := by omega

theorem exceptional_triple (j extra v : Int)
    (a : 1 ≤ j) (b : j ≤ extra+1) (c : 0 ≤ v) :
    -(1+extra) ≤ j-(2*j+1)+min 1 (min 3 (v+2*j+1)) ∧
    1-(1+extra) ≤ j-(2*j+1)+min 2 (min 3 (v+2*j+1)) := by omega

theorem pencil_budget (d eta rest excess : Int)
    (h : rest + (d-2) ≤ 2*(d-eta)-2)
    (k : excess ≤ rest+2*eta) : excess ≤ d := by omega

end FiveTerm

