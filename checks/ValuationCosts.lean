import Std

/-!
Arithmetic core for Optimal valuation costs for successive minima.
0-based ranks, a nonnegative nondecreasing list a (extended constantly
outside its range if necessary). No mathlib dependency. No claim is
made here about heights, geometric input, or the realisation of flags.
-/
namespace ValuationCosts
abbrev Seq := Nat → Nat
def Ordered (a : Seq) : Prop := ∀ i j, i ≤ j → a i ≤ a j
def value (a : Seq) : Nat → Nat
  | 0 => a 0
  | i+1 => max (value a i) (a (i+1) - (i+1))
def w (a : Seq) (i : Nat) := i + value a i
def toll (a : Seq) (i : Nat) := a i - value a i
def total (a : Seq) : Nat → Nat
  | 0 => 0
  | i+1 => total a i + a i
def E (a : Seq) := total (toll a)
def G (a : Seq) := total (value a)
def pick (a f : Seq) (j : Nat) := a (f j)

theorem value_ge {a : Seq} {i j : Nat} (h : i ≤ j) :
    a i - i ≤ value a j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [value]
  | succ j ih =>
    rw [value]
    by_cases h' : i ≤ j
    · have := ih h'
      omega
    · have : i = j+1 := by omega
      subst i
      omega

theorem value_hit (a : Seq) (j : Nat) :
    ∃ i, i ≤ j ∧ value a j = a i - i := by
  induction j with
  | zero => exact ⟨0, Nat.le_refl _, by simp [value]⟩
  | succ j ih =>
    rw [value]
    obtain ⟨i,h,e⟩ := ih
    by_cases h' : value a j ≤ a (j+1) - (j+1)
    · exact ⟨j+1, Nat.le_refl _, by omega⟩
    · exact ⟨i, by omega, by omega⟩

theorem value_le {a : Seq} (ha : Ordered a) (j : Nat) : value a j ≤ a j := by
  obtain ⟨i,h,e⟩ := value_hit a j
  have := ha i j h
  omega

theorem toll_min {a : Seq} (ha : Ordered a) (j : Nat) :
    (∀ i, i ≤ j → toll a j ≤ a j - a i + i) ∧
    (∃ i, i ≤ j ∧ toll a j = a j - a i + i) := by
  unfold toll
  constructor
  · intro i h
    have := value_ge (a:=a) h
    have := ha i j h
    omega
  · obtain ⟨i,h,e⟩ := value_hit a j
    by_cases z : value a j = 0
    · have := value_ge (a:=a) (i:=0) (j:=j) (by omega)
      exact ⟨0, by omega, by omega⟩
    · have := ha i j h
      exact ⟨i,h,by omega⟩

theorem total_identity {a : Seq} (ha : Ordered a) (n : Nat) :
    E a n + G a n = total a n := by
  unfold E G
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, toll]
    have := value_le ha n
    omega

theorem value_mono {a b : Seq} (hab : ∀ i, a i ≤ b i) (j : Nat) :
    value a j ≤ value b j := by
  obtain ⟨i,h,e⟩ := value_hit a j
  have := value_ge (a:=b) h
  have := hab i
  omega

theorem sublist {a f : Seq} (ha : Ordered a) (hf : ∀ i, i ≤ f i) (j : Nat) :
    value a (f j) ≤ value (pick a f) j := by
  obtain ⟨i,h,e⟩ := value_hit a (f j)
  let r := min i j
  have hr : r ≤ j := by unfold r; omega
  have hi : i ≤ f r := by
    by_cases h' : i ≤ j
    · have eq : r = i := by unfold r; omega
      rw [eq]
      exact hf i
    · have eq : r = j := by unfold r; omega
      rw [eq]
      exact h
  have := ha i (f r) hi
  have z := value_ge (a:=pick a f) hr
  unfold pick at z ⊢
  have : r ≤ i := by unfold r; omega
  omega

theorem partition_term {a f : Seq} (ha : Ordered a) (hf : ∀ i, i ≤ f i) (j : Nat) :
    toll (pick a f) j ≤ toll a (f j) := by
  have := sublist ha hf j
  unfold toll
  change a (f j) - value (pick a f) j ≤ _
  omega

theorem staircase (a : Seq) (j : Nat) :
    w a (j+1) = max (a (j+1)) (w a j + 1) := by
  unfold w
  rw [value]
  omega

theorem w_ge {a : Seq} {i j : Nat} (h : i ≤ j) :
    w a i + (j-i) ≤ w a j := by
  obtain ⟨k,hk,e⟩ := value_hit a i
  have := value_ge (a:=a) (i:=k) (j:=j) (by omega)
  unfold w
  omega

theorem sub_w (d f : Seq) (j : Nat) :
    w d (f j) ≤ value (pick (w d) f) j + j := by
  have z := value_ge (a:=pick (w d) f) (i:=j) (j:=j) (by omega)
  unfold pick at z ⊢
  omega

theorem cost_equal (a : Seq) (j : Nat) : value (w a) j = value a j := by
  have h := value_ge (a:=w a) (i:=j) (j:=j) (by omega)
  obtain ⟨i,hi,e⟩ := value_hit (w a) j
  obtain ⟨l,hl,f⟩ := value_hit a i
  have := value_ge (a:=a) (i:=l) (j:=j) (by omega)
  unfold w at e h ⊢
  omega

/- I = increasing coordinate pivots, J = decreasing coordinate pivots
   sorted increasingly, K = decreasing jet pivots sorted increasingly.
   Each position has nonnegative excess. If a pivot is shifted, at
   least one term gains a unit. -/
theorem pivot_step {d I J K : Seq} (hd : Ordered d) (hI : ∀ i, i ≤ I i)
    (j : Nat) (hJ : I j ≤ J j) (hK : I j ≤ K j) :
    w d (I j) ≤ K j + value (pick d I) j ∧
    w d (I j) ≤ K j + value (pick (w d) J) j ∧
    ((j < J j ∨ I j < K j) →
      w d (I j) < K j + value (pick (w d) J) j) := by
  have h := sublist hd hI j
  have i := hI j
  have s := sub_w d J j
  have z := w_ge (a:=d) hJ
  have e : w d (I j) = I j + value d (I j) := rfl
  omega

theorem aggregate {a b : Seq} (n : Nat) (h : ∀ i, i < n → a i ≤ b i) :
    total a n ≤ total b n ∧
    ((∃ i, i < n ∧ a i < b i) → total a n < total b n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    obtain ⟨l,g⟩ := ih (fun i hi => h i (by omega))
    have z := h n (by omega)
    simp only [total]
    constructor
    · omega
    · rintro ⟨i,hi,e⟩
      by_cases u : i < n
      · have := g ⟨i,u,e⟩
        omega
      · have : i = n := by omega
        subst i
        omega

end ValuationCosts
#print axioms ValuationCosts.toll_min
#print axioms ValuationCosts.partition_term
#print axioms ValuationCosts.pivot_step
#print axioms ValuationCosts.aggregate

