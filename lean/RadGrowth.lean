import RadPolynomials
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-! The finite test for unbounded coordinates of a monotone count orbit. -/
namespace PatternLift
variable {I : Type} {x y z u : I → ℕ}

theorem mon_le (le : ∀ i, x i ≤ y i) (a : List I) : mon x a ≤ mon y a := by
  induction a with
  | nil => exact le_rfl
  | cons i a ih => exact Nat.mul_le_mul (le i) ih

theorem mon_grow (le : ∀ i, z i ≤ u i)
    (pos : ∀ i, 0 < y i → 0 < u i) (grow : ∀ i, x i < y i → z i < u i)
    (a : List I) (ha : mon x a < mon y a) : mon z a < mon u a := by
  induction a with
  | nil => exact (lt_irrefl _ ha).elim
  | cons i a ih =>
    rw [mon,mon] at ha ⊢
    have p : 0 < y i * mon y a := lt_of_le_of_lt (Nat.zero_le _) ha
    have hi := pos i (Nat.pos_of_mul_pos_right p)
    have hv := mon_support pos a (Nat.pos_of_mul_pos_left p)
    by_cases h : x i < y i
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (mon_le le a))
        (Nat.mul_lt_mul_of_pos_right (grow i h) hv)
    · have hl : mon x a < mon y a := by
        by_contra! c
        exact (not_le.mpr ha) (Nat.mul_le_mul (le_of_not_gt h) c)
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (le i))
        (Nat.mul_lt_mul_of_pos_left (ih hl) hi)

theorem poly_grow (le : ∀ i, z i ≤ u i)
    (pos : ∀ i, 0 < y i → 0 < u i) (grow : ∀ i, x i < y i → z i < u i)
    (q : List (List I)) : poly x q < poly y q → poly z q < poly u q := by
  induction q with
  | nil => exact id
  | cons a q ih =>
    have h := mon_grow le pos grow a
    have m := mon_le le a
    have n : poly z q ≤ poly u q := by
      clear ih
      induction q with
      | nil => exact le_rfl
      | cons b q k => exact Nat.add_le_add (mon_le le b) k
    simp only [poly]
    omega

variable [Fintype I] (v : ℕ → I → ℕ)
def profile (n : ℕ) : Finset I × Finset I :=
  (support (v (n+1)), Finset.univ.filter (fun i => v n i < v (n+1) i))

theorem profile_mem (n : ℕ) (i : I) :
    i ∈ (profile v n).2 ↔ v n i < v (n+1) i := by simp [profile]

theorem profile_repeat :
    ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card (Finset I × Finset I) ∧ profile v a = profile v b := by
  let M := Fintype.card (Finset I × Finset I)
  let f : Fin (M+1) → Finset I × Finset I := fun i => profile v i.val
  have h : ¬ Function.Injective f := by
    intro inj
    have e := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin] at e
    exact (Nat.not_succ_le_self M) e
  rw [Function.Injective] at h
  push_neg at h
  obtain ⟨i,j,s,t⟩ := h
  rcases lt_or_gt_of_ne t with g | g
  · exact ⟨i.val,j.val,g,Nat.le_of_lt_succ j.isLt,s⟩
  · exact ⟨j.val,i.val,g,Nat.le_of_lt_succ i.isLt,s.symm⟩

variable (inc : ∀ n i, v n i ≤ v (n+1) i)
    (P : I → List (List I)) (step : ∀ n i, v (n+1) i = poly (v n) (P i))
include inc step

theorem profile_step {a b : ℕ} (h : profile v a = profile v b) :
    profile v (a+1) = profile v (b+1) := by
  have aux (k l : ℕ) (e : profile v k = profile v l) :
      (profile v (k+1)).1 ⊆ (profile v (l+1)).1 ∧
      (profile v (k+1)).2 ⊆ (profile v (l+1)).2 := by
    have pos (i : I) (w : 0 < v (k+1) i) : 0 < v (l+1) i := by
      have mem : i ∈ (profile v k).1 := (support_mem _ _).mpr w
      rw [e] at mem
      exact (support_mem _ _).mp mem
    have grow (i : I) (w : v k i < v (k+1) i) : v l i < v (l+1) i := by
      have mem := (profile_mem v k i).mpr w
      rw [e] at mem
      exact (profile_mem _ _ _).mp mem
    constructor
    · intro i hi
      apply (support_mem _ _).mpr
      have g := (support_mem (v (k+1+1)) i).mp hi
      rw [step] at g ⊢
      exact poly_support pos (P i) g
    · intro i hi
      apply (profile_mem _ _ _).mpr
      have g := (profile_mem v (k+1) i).mp hi
      rw [step (k+1), step k] at g
      rw [step (l+1), step l]
      exact poly_grow (inc l) pos grow (P i) g
  have m := aux a b h
  have n := aux b a h.symm
  exact Prod.ext (Finset.Subset.antisymm m.1 n.1) (Finset.Subset.antisymm m.2 n.2)

end PatternLift

#print axioms PatternLift.mon_le
#print axioms PatternLift.mon_grow
#print axioms PatternLift.poly_grow
#print axioms PatternLift.profile_mem
#print axioms PatternLift.profile_repeat
#print axioms PatternLift.profile_step
