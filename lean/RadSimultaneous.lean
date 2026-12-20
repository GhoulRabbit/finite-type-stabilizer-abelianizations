import RadRecords
import Mathlib.Tactic.Choose

/-! Transport a single bounded representative along an entire class
of related maps.  This avoids any dependence on the number of vertices. -/
noncomputable section
namespace PatternLift
variable {K H I J V : Type} [Group K] [Group H]

def Related (W : Frame K I J) (f g : K →* H) : Prop :=
  ∃ a ∈ W.A, ∃ b : MulAut H, ∀ k, g k = b (f (a k))

theorem related_refl (W : Frame K I J) (f : K →* H) : Related W f f :=
  ⟨1,W.A.one_mem,1,fun _ => rfl⟩

theorem related_symm (W : Frame K I J) {f g : K →* H} :
    Related W f g → Related W g f := by
  rintro ⟨a,ha,b,h⟩
  exact ⟨a⁻¹,W.A.inv_mem ha,b⁻¹,fun k => by
    rw [h,MulAut.apply_inv_self,MulAut.inv_apply_self]⟩

theorem related_trans (W : Frame K I J) {f g p : K →* H} :
    Related W f g → Related W g p → Related W f p := by
  rintro ⟨a,ha,b,h⟩ ⟨c,hc,d,e⟩
  exact ⟨a*c,W.A.mul_mem ha hc,d*b,fun k => by
    rw [e,h,MulAut.mul_apply,MulAut.mul_apply]⟩

def twist (f : K →* H) (a : MulAut K) (b : MulAut H) : K →* H :=
  MonoidHom.mk' (fun k => b (f (a k))) (by intro x y; dsimp only; rw [map_mul,map_mul,map_mul])

theorem choose_orbit (W : Frame K I J) (f : V → K →* H) :
    ∃ rep : V → V, (∀ i, Related W (f (rep i)) (f i)) ∧
      ∀ i j, Related W (f i) (f j) → rep i = rep j := by
  classical
  let cls (i : V) := {j | Related W (f j) (f i)}
  have ne (i : V) : (cls i).Nonempty := ⟨i,related_refl W _⟩
  refine ⟨fun i => (ne i).some,fun i => (ne i).some_mem,?_⟩
  intro i j h
  have e : cls i = cls j := by
    ext k
    exact ⟨fun l => related_trans W l h, fun l => related_trans W l (related_symm W h)⟩
  exact (show ∀ (s t : Set V) (hs : s.Nonempty) (ht : t.Nonempty),
    s = t → hs.some = ht.some from by rintro s _ hs ht rfl; rfl) _ _ _ _ e

theorem preserve_edges (W : Frame K I J) (L : ℕ → Subgroup K)
    (stable : ∀ n, ∀ a ∈ W.A, ∀ k ∈ L n, a k ∈ L n)
    (c : ℕ) (lower : ∀ f : K →* H, (∃ n, Cuts L n f) →
      ∃ g : K →* H, Cuts L c g ∧ stamp W f = stamp W g)
    (f : V → K →* H) (hf : ∀ i, ∃ n, Cuts L n (f i)) :
    ∃ g : V → K →* H,
      (∀ i, Cuts L c (g i)) ∧
      (∀ i, Set.range (f i) = Set.range (g i)) ∧
      (∀ i, ∀ k ∈ Marked W, f i k = g i k) ∧
      (∀ i j, ∀ a ∈ W.A, ∀ b : MulAut H,
        (∀ k, f j (a k) = b (f i k)) → ∀ k, g j (a k) = b (g i k)) := by
  classical
  obtain ⟨r,h1,h2⟩ := choose_orbit W f
  unfold Related at h1
  choose a ha b hab using h1
  choose F hF hS using fun i => lower (f i) (hf i)
  refine ⟨fun i => twist (F (r i)) (a i) (b i),?_,?_,?_,?_⟩
  · intro i k hk
    change b i (F (r i) (a i k)) = 1
    rw [hF _ _ (stable c _ (ha i) k hk), map_one]
  · intro i
    have he := same_range W (hS (r i))
    ext y
    constructor
    · rintro ⟨k,rfl⟩
      obtain ⟨t,ht⟩ := (show f (r i) (a i k) ∈ Set.range (F (r i)) from
        he ▸ Set.mem_range_self _)
      refine ⟨(a i)⁻¹ t,?_⟩
      change b i (F (r i) (a i ((a i)⁻¹ t))) = f i k
      rw [MulAut.apply_inv_self,ht,hab i k]
    · rintro ⟨k,rfl⟩
      obtain ⟨t,ht⟩ := (show F (r i) (a i k) ∈ Set.range (f (r i)) from
        he.symm ▸ Set.mem_range_self _)
      refine ⟨(a i)⁻¹ t,?_⟩
      change f i ((a i)⁻¹ t) = b i (F (r i) (a i k))
      rw [hab,MulAut.apply_inv_self,ht]
  · intro i k hk
    rw [hab i k,same_marked W (hS (r i)) _ (W.invariant _ (ha i) k hk)]
    rfl
  · intro i j u hu v edge k
    have hij : r i = r j := h2 i j ⟨u⁻¹,W.A.inv_mem hu,v,fun t => by
      simpa only [MulAut.apply_inv_self] using edge (u⁻¹ t)⟩
    have loop : ∀ x, f (r i) ((a j * u * (a i)⁻¹) x) =
        ((b j)⁻¹ * v * b i) (f (r i) x) := by
      intro x
      have e := edge ((a i)⁻¹ x)
      rw [hab j,hab i,← hij,MulAut.apply_inv_self] at e
      rw [MulAut.mul_apply,MulAut.mul_apply,MulAut.mul_apply,MulAut.mul_apply,
        ← e, MulAut.inv_apply_self]
    have eq := same_loop W (hS (r i)) _ (W.A.mul_mem (W.A.mul_mem (ha j) hu)
      (W.A.inv_mem (ha i))) _ loop (a i k)
    change b j (F (r j) (a j (u k))) = v (b i (F (r i) (a i k)))
    rw [MulAut.mul_apply,MulAut.mul_apply,MulAut.inv_apply_self,
      MulAut.mul_apply,MulAut.mul_apply] at eq
    rw [← hij,eq,MulAut.apply_inv_self]

end PatternLift
end

#print axioms PatternLift.related_refl
#print axioms PatternLift.related_symm
#print axioms PatternLift.related_trans
#print axioms PatternLift.choose_orbit
#print axioms PatternLift.preserve_edges
