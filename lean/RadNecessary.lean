import RadKernel

/-! Both necessary finite-generation tests from smallness, in the
coordinate model of a group of finite type used in Theorem 1.1. -/
noncomputable section
namespace PatternLift
open PatternCharacters PatternCharacters.RegularTree
attribute [local instance] levelTopology topGroup
variable {X : Type} {P : Subgroup (Aut X)} {m : ℕ}

theorem small_derived [Finite X] (hm : level X (m+1) ≤ P) (s : Small P) :
    ∃ L, (fixThrough P L).subgroupOf (fixThrough P m) ≤
      (commutator (fixThrough P m)).topologicalClosure := by
  obtain ⟨L,floor⟩ := character_floor hm s
  refine ⟨L,?_⟩
  intro g hg
  apply in_closed_derived
  intro n
  let K := fixThrough P m
  let p : K →* Abelianization K := Abelianization.of
  let M := (fixThrough P n).subgroupOf K
  let R := M.map p
  let q := (QuotientGroup.mk' R).comp p
  have q0 (x : K) (hx : x.val ∈ fixThrough P n) : q x = 1 :=
    (QuotientGroup.eq_one_iff (N := R) (p x)).mpr ⟨x,hx,rfl⟩
  have hzero : Additive.ofMul (q g) = 0 := by
    apply CharacterModule.eq_zero_of_character_apply
    intro c
    let χ : K →* Circle := MonoidHom.mk' (fun a => Multiplicative.ofAdd
      (c (Additive.ofMul (q a)))) (by
        intro a b
        dsimp only
        rw [map_mul]
        exact congrArg Multiplicative.ofAdd (map_add c (Additive.ofMul (q a)) (Additive.ofMul (q b))))
    have lev : FiniteLevel χ := by
      refine ⟨n,?_⟩
      intro x hx
      change Multiplicative.ofAdd (c (Additive.ofMul (q x))) = 1
      rw [q0 x hx]
      exact congrArg Multiplicative.ofAdd (map_zero c)
    exact congrArg Multiplicative.toAdd (floor χ lev g hg)
  have eq : q g = 1 := congrArg Additive.toMul hzero
  obtain ⟨v,hv,ev⟩ := (QuotientGroup.eq_one_iff (N := R) (p g)).mp eq
  refine ⟨g*v⁻¹,?_,?_⟩
  · rw [← Abelianization.ker_of,MonoidHom.mem_ker]
    change p (g*v⁻¹) = 1
    rw [map_mul,map_inv,ev,mul_inv_cancel]
  · rw [show (g*v⁻¹)⁻¹*g = v by group]
    exact hv

theorem small_finite_ab [Finite X] (hm : level X (m+1) ≤ P) (s : Small P) :
    Finite (TopologicalAbelianization (fixThrough P m)) := by
  obtain ⟨L,le⟩ := small_derived hm s
  letI : (fixThrough P L).FiniteIndex := fix_index P L
  letI : ((fixThrough P L).subgroupOf (fixThrough P m)).FiniteIndex :=
    Subgroup.instFiniteIndex_subgroupOf _ _
  letI : (commutator (fixThrough P m)).topologicalClosure.FiniteIndex :=
    Subgroup.finiteIndex_of_le le
  exact Subgroup.finite_quotient_of_finiteIndex

theorem pattern_necessary [Finite X] (m : ℕ)
    (R : Subgroup (Equiv.Perm (Trunc X (m+1))))
    [Infinite (permitted (patterns R))] (s : Small (patterns R)) :
    Finite (TopologicalAbelianization (fixThrough (patterns R) m)) ∧
    ∃ L : ℕ, 0 < L ∧ ∀ v : List X, v.length = L →
      ∃ k : fixThrough (patterns R) m, act k.val.val v ≠ v :=
  ⟨small_finite_ab (patt_le R) s, pattern_moved_block _ _ s⟩

end PatternLift

#print axioms PatternLift.small_derived
#print axioms PatternLift.small_finite_ab
#print axioms PatternLift.pattern_necessary
