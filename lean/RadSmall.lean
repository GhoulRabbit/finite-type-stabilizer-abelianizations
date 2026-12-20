import RadFixed

/-! A fixed-vertex obstruction for actual groups of finite type. -/
noncomputable section
namespace PatternLift
open PatternCharacters.RegularTree
attribute [local instance] levelTopology
variable {X : Type} {P : Subgroup (Aut X)} {m : ℕ}

theorem stable_layers
    (h : fixThrough P m ≤ fixThrough P (m+1)) (n : ℕ) :
    fixThrough P m ≤ fixThrough P (m+n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    intro a ha
    have e := (level_step m a.val).mp (h ha)
    rw [← Nat.add_assoc]
    exact (level_step (m+n) a.val).mpr ⟨e.1,fun x =>
      ih (show sub P a x ∈ fixThrough P m from e.2 x)⟩

theorem active_layer [Finite X] [Infinite (permitted P)] (m : ℕ) :
    ∃ a : fixThrough P m, a.val ∉ fixThrough P (m+1) := by
  classical
  by_contra! no
  have h : fixThrough P m ≤ fixThrough P (m+1) := fun a ha => no ⟨a,ha⟩
  let f := (restrictTo (X := X) m).comp (permitted P).subtype
  have inj : Function.Injective f := by
    intro a b hab
    have k : a⁻¹*b ∈ fixThrough P m := by
      change (a⁻¹*b).val ∈ level X m
      rw [← ker_restriction]
      change f (a⁻¹*b) = 1
      rw [map_mul,map_inv,hab,inv_mul_cancel]
    have e : a⁻¹ * b = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      apply Equiv.Perm.ext
      intro w
      exact (show (a⁻¹*b).val ∈ level X (m+w.length) from
        stable_layers h w.length k) w (Nat.le_add_left _ _)
    exact (inv_mul_eq_one.mp e)
  letI : Finite (Trunc X m) := finite_level_words _
  exact (Finite.of_injective f inj).false

def Small (P : Subgroup (Aut X)) : Prop :=
  ∀ n : ℕ, {H : Subgroup (permitted P) | IsOpen (H : Set (permitted P)) ∧
    H.index = n}.Finite

theorem bounded_open (small : Small P) (n : ℕ) :
    {H : Subgroup (permitted P) | IsOpen (H : Set (permitted P)) ∧ H.index ≤ n}.Finite := by
  have e := Set.finite_iUnion (fun i : Fin (n+1) => small i.val)
  apply e.subset
  rintro H ⟨ho,hi⟩
  exact Set.mem_iUnion.mpr ⟨⟨H.index,Nat.lt_succ_of_le hi⟩,ho,rfl⟩

theorem moved_block [Finite X] [Infinite (permitted P)]
    (hm : level X (m+1) ≤ P) (small : Small P) :
    ∃ L : ℕ, 0 < L ∧ ∀ v : List X, v.length = L →
      ∃ k : fixThrough P m, act k.val.val v ≠ v := by
  classical
  obtain ⟨a,ha⟩ := active_layer (P := P) m
  by_contra! no
  choose v len fixed using fun n : ℕ => no (n+1) (Nat.zero_lt_succ n)
  let N := Nat.card (Equiv.Perm (Trunc X (m+1))) * (fixThrough P m).index
  let S := {H : Subgroup (permitted P) | IsOpen (H : Set (permitted P)) ∧ H.index ≤ N}
  letI : Fintype S := (bounded_open small N).fintype
  have hv (n : ℕ) : Fixed P m (v n) := fixed n
  let u : ℕ → S := fun n => ⟨localKernel (hv n), local_open (hv n), local_index (hv n)⟩
  have inj : Function.Injective u := by
    intro i j eq
    have e : localKernel (hv i) = localKernel (hv j) := congrArg Subtype.val eq
    rcases lt_trichotomy i j with d | d | d
    · exact (local_distinct hm a ha _ _ (by rw [len,len]; omega) e).elim
    · exact d
    · exact (local_distinct hm a ha _ _ (by rw [len,len]; omega) e.symm).elim
  exact (Finite.of_injective u inj).false

theorem pattern_moved_block [Finite X] (m : ℕ)
    (R : Subgroup (Equiv.Perm (Trunc X (m+1))))
    [Infinite (permitted (patterns R))] (small : Small (patterns R)) :
    ∃ L : ℕ, 0 < L ∧ ∀ v : List X, v.length = L →
      ∃ k : fixThrough (patterns R) m, act k.val.val v ≠ v :=
  moved_block (patt_le R) small

end PatternLift

#print axioms PatternLift.stable_layers
#print axioms PatternLift.active_layer
#print axioms PatternLift.bounded_open
#print axioms PatternLift.moved_block
#print axioms PatternLift.pattern_moved_block
