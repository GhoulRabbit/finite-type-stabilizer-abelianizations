import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Basic

/-! Uniform support time for iteration of nonnegative integral polynomials.
Monomials are lists of variables. Repeating a monomial encodes its coefficient. -/
namespace PatternLift
variable {I : Type}

def mon (x : I → ℕ) : List I → ℕ
  | [] => 1
  | i :: w => x i * mon x w

def poly (x : I → ℕ) : List (List I) → ℕ
  | [] => 0
  | w :: q => mon x w + poly x q

theorem mon_support {x y : I → ℕ} (h : ∀ i, 0 < x i → 0 < y i)
    (w : List I) : 0 < mon x w → 0 < mon y w := by
  induction w with
  | nil => exact id
  | cons a w ih =>
    intro e
    exact Nat.mul_pos (h a (Nat.pos_of_mul_pos_right e))
      (ih (Nat.pos_of_mul_pos_left e))

theorem poly_support {x y : I → ℕ} (h : ∀ i, 0 < x i → 0 < y i)
    (q : List (List I)) : 0 < poly x q → 0 < poly y q := by
  induction q with
  | nil => exact id
  | cons a q ih =>
    have m := mon_support h a
    rw [poly,poly]
    omega

def support [Fintype I] (x : I → ℕ) : Finset I := Finset.univ.filter (fun i => 0 < x i)

theorem support_mem [Fintype I] (x : I → ℕ) (i : I) :
    i ∈ support x ↔ 0 < x i := by simp [support]

theorem support_equal [Fintype I] (v : ℕ → I → ℕ)
    (inc : ∀ n i, v n i ≤ v (n+1) i) :
    ∃ n ≤ Fintype.card I, support (v (n+1)) = support (v n) := by
  by_contra! no
  have lower (k : ℕ) (hk : k ≤ Fintype.card I + 1) : k ≤ (support (v k)).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have a := ih (by omega)
      have sub : support (v k) ⊆ support (v (k+1)) := by
        intro i e
        exact (support_mem _ _).mpr (lt_of_lt_of_le ((support_mem _ _).mp e) (inc k i))
      have strict : support (v k) ⊂ support (v (k+1)) :=
        ⟨sub,fun h => no k (by omega) (Finset.Subset.antisymm h sub)⟩
      exact lt_of_le_of_lt a (Finset.card_lt_card strict)
  have e := lower _ le_rfl
  have h := Finset.card_le_univ (support (v (Fintype.card I+1)))
  omega

theorem uniform_support [Fintype I] (v : ℕ → I → ℕ)
    (inc : ∀ n i, v n i ≤ v (n+1) i)
    (P : I → List (List I)) (step : ∀ n i, v (n+1) i = poly (v n) (P i)) :
    ∃ c ≤ Fintype.card I, ∀ q : List (List I),
      (∃ n, 0 < poly (v n) q) ↔ 0 < poly (v c) q := by
  obtain ⟨c,le,eq⟩ := support_equal v inc
  have b (n : ℕ) (i : I) : 0 < v n i → 0 < v c i := by
    induction n generalizing i with
    | zero =>
      have mono : Monotone (fun j => v j i) := monotone_nat_of_le_succ fun j => inc j i
      exact fun h => lt_of_lt_of_le h (mono (Nat.zero_le c))
    | succ n ih =>
      intro h
      rw [step] at h
      have u : 0 < v (c+1) i := (step c i).symm ▸ poly_support ih (P i) h
      exact (support_mem _ _).mp (eq ▸ (support_mem _ _).mpr u)
  exact ⟨c,le,fun q => ⟨fun ⟨n,h⟩ => poly_support (b n) q h,fun h => ⟨c,h⟩⟩⟩

end PatternLift

#print axioms PatternLift.mon_support
#print axioms PatternLift.poly_support
#print axioms PatternLift.support_mem
#print axioms PatternLift.support_equal
#print axioms PatternLift.uniform_support
