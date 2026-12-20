import RadCut

/-! Preserve the full image, even for a proper solution of an embedding
problem with nonabelian kernel. Here ι identifies H with that kernel. -/
noncomputable section
namespace PatternLift

variable {K H E V I J B F : Type}
  [Group K] [Group H] [Group E] [Group B] [Group F] [Finite V]
  {W : Frame K I J} (T : Cut B F V W)

theorem parallel_assembly (ι : H →* E) (old : B →* E)
    (f g : V → K →* H) (forig : ∀ i k, old (T.box (pin i k)) = ι (f i k))
    (r : ∀ i, Set.range (f i) = Set.range (g i)) :
    ∃ q : (V → K) →* E, ∀ i k, q (pin i k) = ι (g i k) := by
  apply assemble (fun i => ι.comp (g i))
  intro i j hij k l
  obtain ⟨x,ex⟩ := (show g i k ∈ Set.range (f i) from (r i).symm ▸ Set.mem_range_self k)
  obtain ⟨y,ey⟩ := (show g j l ∈ Set.range (f j) from (r j).symm ▸ Set.mem_range_self l)
  change ι (g i k) * ι (g j l) = ι (g j l) * ι (g i k)
  rw [← ex,← ey,← forig,← forig,← map_mul old,← map_mul old,← map_mul T.box,← map_mul T.box,pin_comm hij]

omit [Finite V] in
theorem same_cut_image {p q : B →* E}
    (top : ∀ a, p (T.sectionRep a) = q (T.sectionRep a))
    (eq : Set.range (p.comp T.box) = Set.range (q.comp T.box)) :
    Set.range p = Set.range q := by
  have sub (u v : B →* E) (t : ∀ a, u (T.sectionRep a) = v (T.sectionRep a))
      (e : Set.range (u.comp T.box) = Set.range (v.comp T.box)) : Set.range u ⊆ Set.range v := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨z,hz⟩ := T.covers x
    obtain ⟨y,hy⟩ := (show (u.comp T.box) z ∈ Set.range (v.comp T.box) from
      e ▸ Set.mem_range_self z)
    refine ⟨T.box y * T.sectionRep (T.π x),?_⟩
    change v (T.box y) = u (T.box z) at hy
    rw [map_mul,hy,← t,← map_mul,hz.symm]
  exact Set.Subset.antisymm (sub p q top eq) (sub q p (fun i => (top i).symm) eq.symm)

theorem conjugate_extension (ι : H →* E) (inj : Function.Injective ι) (old : B →* E)
    (β : F → MulAut H)
    (conj : ∀ a k, old (T.sectionRep a) * ι k * (old (T.sectionRep a))⁻¹ = ι (β a k))
    (f g : V → K →* H) (forig : ∀ i k, old (T.box (pin i k)) = ι (f i k))
    (edges : ∀ i j, ∀ u ∈ W.A, ∀ b : MulAut H,
        (∀ k, f j (u k) = b (f i k)) → ∀ k, g j (u k) = b (g i k))
    (q : (V → K) →* E) (hq : ∀ i k, q (pin i k) = ι (g i k)) :
    ∀ a z, old (T.sectionRep a) * q z = q (T.action a z) * old (T.sectionRep a) := by
  intro a z
  apply mul_inv_eq_iff_eq_mul.mp
  let p := (MulAut.conj (old (T.sectionRep a))).toMonoidHom.comp q
  change p z = (q.comp (T.action a)) z
  apply compare_coordinates
  intro i
  obtain ⟨j,u,hu,e⟩ := T.transport a i
  have edge (k : K) : f j (u k) = β a (f i k) := by
    apply inj
    rw [← conj,← forig,← forig,← e,← map_mul old,T.conjugate,map_mul,mul_inv_cancel_right]
  change old (T.sectionRep a) * q (pin i (z i)) * (old (T.sectionRep a))⁻¹ =
    q (T.action a (pin i (z i)))
  rw [e,hq,hq,conj,edges i j u hu (β a) edge]

end PatternLift
end

#print axioms PatternLift.parallel_assembly
#print axioms PatternLift.same_cut_image
#print axioms PatternLift.conjugate_extension
