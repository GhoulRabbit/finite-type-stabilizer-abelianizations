import RadConjugate

/-! A single depth for all cuts of a given frame, all groups above them
and all extension targets with the indicated kernel. -/
noncomputable section
namespace PatternLift

variable {K H I J : Type} [Group K] [Group H]

theorem uniform_cut [Finite I] [Finite J] [Finite H]
    (W : Frame K I J) (L : ℕ → Subgroup K) (dec : Antitone L)
    (stable : ∀ n, ∀ a ∈ W.A, ∀ k ∈ L n, a k ∈ L n) :
    ∃ c : ℕ, ∀ {V B F E Q : Type} [Finite V] [Group B] [Group F] [Group E] [Group Q]
      (T : Cut B F V W) (ι : H →* E) (_ : Function.Injective ι) (ρ : E →* Q)
      (_ : ∀ h, ρ (ι h) = 1) (old : B →* E) (β : F → MulAut H)
      (_ : ∀ a k, old (T.sectionRep a) * ι k * (old (T.sectionRep a))⁻¹ = ι (β a k))
      (f : V → K →* H)
      (_ : ∀ i k, old (T.box (pin i k)) = ι (f i k)) (_ : ∀ i, ∃ n, Cuts L n (f i)),
      ∃ new : B →* E, ρ.comp new = ρ.comp old ∧ Set.range new = Set.range old ∧
        (∀ a, new (T.sectionRep a) = old (T.sectionRep a)) ∧
        (∀ i, Set.range (fun k => new (T.box (pin i k))) =
          Set.range (fun k => old (T.box (pin i k)))) ∧
        ∀ z, (∀ i, z i ∈ L c) → new (T.box z) = 1 := by
  obtain ⟨c,hc⟩ := bounded_records (H := H) W L dec
  refine ⟨c,?_⟩
  intro V B F E Q _ _ _ _ _ T ι inj ρ kill old β conj f forig hf
  obtain ⟨g,hg,r,m,e⟩ := preserve_edges W L stable c hc f hf
  obtain ⟨q,hq⟩ := parallel_assembly T ι old f g forig r
  have agree (d : V → K) (hd : ∀ i, d i ∈ Marked W) : q d = old (T.box d) := by
    change q d = (old.comp T.box) d
    apply compare_coordinates
    intro i
    rw [MonoidHom.comp_apply,hq,forig,m i _ (hd i)]
  have eqv := conjugate_extension T ι inj old β conj f g forig e q hq
  obtain ⟨p,hp,hbox⟩ := glue T old q eqv agree
  have eq (i : V) : Set.range (fun k => p (T.box (pin i k))) =
      Set.range (fun k => old (T.box (pin i k))) := by
    have pic (h : K → H) : Set.range (fun k => ι (h k)) = ι '' Set.range h := by
      rw [← Set.range_comp]
      rfl
    simp only [hbox,hq,forig,pic, r i]
  refine ⟨p,?_,same_cut_image T hp (same_product_image _ _ eq),hp,eq,?_⟩
  · ext x
    obtain ⟨z,hz⟩ := T.covers x
    have eb : (ρ.comp (p.comp T.box)) z = (ρ.comp (old.comp T.box)) z := by
      apply compare_coordinates
      intro i
      simp only [MonoidHom.comp_apply,hbox,hq,forig,kill]
    change ρ (p (T.box z)) = ρ (old (T.box z)) at eb
    rw [hz,MonoidHom.comp_apply,MonoidHom.comp_apply,map_mul,map_mul,map_mul,map_mul,
      hp,eb]
  · intro z hz
    rw [hbox]
    change q z = (1 : (V → K) →* E) z
    apply compare_coordinates
    intro i
    rw [hq,hg i _ (hz i),map_one]
    rfl

end PatternLift
end

#print axioms PatternLift.uniform_cut
