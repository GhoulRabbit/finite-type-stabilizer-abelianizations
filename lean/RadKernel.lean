import RadSmall

/-! Smallness bounds the depth of every finite-level character on the
pattern stabilizer, by bounding the indices of its kernels. -/
noncomputable section
namespace PatternLift
open PatternCharacters PatternCharacters.RegularTree
attribute [local instance] levelTopology
variable {X : Type} {P : Subgroup (Aut X)} {m : ℕ}

theorem common_floor (s : Small P) (N : ℕ) :
    ∃ L, ∀ H : Subgroup (permitted P), IsOpen (H : Set (permitted P)) →
      H.index ≤ N → fixThrough P L ≤ H := by
  classical
  let S := {H : Subgroup (permitted P) | IsOpen (H : Set (permitted P)) ∧ H.index ≤ N}
  letI : Fintype S := (bounded_open s N).fintype
  choose j hj using (fun i : S => open_level i.val i.property.1)
  obtain ⟨L,le⟩ := (Set.finite_range j).bddAbove
  refine ⟨L,?_⟩
  intro H op ind g hg
  let i : S := ⟨H,op,ind⟩
  exact hj i (level_le (le (Set.mem_range_self i)) (show g.val ∈ level X L from hg))

theorem open_of_level {H : Subgroup (permitted P)} {n : ℕ}
    (incl : fixThrough P n ≤ H) : IsOpen (H : Set (permitted P)) := by
  intro a ha
  refine ⟨n,?_⟩
  intro b hb
  have t := H.mul_mem (incl (show b⁻¹ * a ∈ fixThrough P n from hb)) (H.inv_mem ha)
  rw [mul_inv_cancel_right] at t
  simpa using H.inv_mem t

abbrev Circle := Multiplicative Torus

theorem char_bound {E : ℕ} (he : 0 < E) {K : Type} [Group K] (χ : K →* Circle)
    (bound : ∀ a, (χ a)^E = 1) :
    χ.ker.index ≤ Nat.card {a : Torus // E • a = 0} := by
  letI : Fintype {a : Torus // E • a = 0} := (finite_killed E he).fintype
  rw [Subgroup.index_ker]
  let f : χ.range → {a : Torus // E • a = 0} := fun a => ⟨a.val.toAdd,by
    obtain ⟨x,hx⟩ := a.property
    rw [← hx]
    exact congrArg Multiplicative.toAdd (bound x)⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h =>
    Subtype.ext (congrArg Multiplicative.ofAdd (congrArg (fun t : {a : Torus // E • a = 0} => t.val) h)))

def FiniteLevel (χ : fixThrough P m →* Circle) :=
  ∃ n, ∀ a : fixThrough P m, a.val ∈ fixThrough P n → χ a = 1

theorem character_floor [Finite X] (hm : level X (m+1) ≤ P) (s : Small P) :
    ∃ L : ℕ, ∀ χ : fixThrough P m →* Circle, FiniteLevel χ →
      ∀ a : fixThrough P m, a.val ∈ fixThrough P L → χ a = 1 := by
  obtain ⟨E,he,bound⟩ := finite_type_power hm
  obtain ⟨L,small⟩ := common_floor s
    (Nat.card {a : Torus // E • a = 0} * (fixThrough P m).index)
  refine ⟨L,?_⟩
  rintro χ ⟨n,hn⟩ a ha
  have kill (x : fixThrough P m) : (χ x)^E = 1 := by
    obtain ⟨d,hd,e⟩ := bound (fixThrough P m) le_rfl x n
    have kd : χ d = 1 := by
      have q : commutator (fixThrough P m) ≤ χ.ker := Abelianization.commutator_subset_ker χ
      exact q hd
    have v := hn _ e
    rw [map_mul,map_inv,kd,inv_one,one_mul,map_pow] at v
    exact v
  let H := χ.ker.map (fixThrough P m).subtype
  have op : IsOpen (H : Set (permitted P)) := by
    apply open_of_level (n := max n m)
    intro x hx
    have j : x.val ∈ level X (max n m) := hx
    let y : fixThrough P m := ⟨x,level_le (le_max_right n m) j⟩
    exact ⟨y,hn y (level_le (le_max_left n m) j),rfl⟩
  have ind : H.index ≤ Nat.card {a : Torus // E • a = 0} * (fixThrough P m).index := by
    rw [show H.index = _ from Subgroup.index_map_subtype χ.ker]
    exact Nat.mul_le_mul_right _ (char_bound he χ kill)
  obtain ⟨b,hb,e⟩ := small H op ind ha
  have eq : b = a := Subtype.ext e
  exact eq ▸ (show χ b = 1 from hb)

end PatternLift

#print axioms PatternLift.common_floor
#print axioms PatternLift.open_of_level
#print axioms PatternLift.char_bound
#print axioms PatternLift.character_floor
