import RadRecords
import Mathlib.Tactic.Choose

/-! The finite direct product below the cut.  The target may be nonabelian. -/
noncomputable section
open scoped Classical
namespace PatternLift
variable {V K E : Type} [Group K] [Group E]

def pin (i : V) (k : K) (v : V) : K := if v = i then k else 1

theorem pin_comm {i j : V} (ne : i ≠ j) (k l : K) :
    pin i k * pin j l = pin j l * pin i k := by
  funext v
  by_cases h : v = i
  · subst v; simp [pin,ne]
  · simp [pin,h]

theorem compare_coordinates [Finite V] (f g : (V → K) →* E) (x y : V → K)
    (h : ∀ i, f (pin i (x i)) = g (pin i (y i))) : f x = g y := by
  letI := Fintype.ofFinite V
  let cut (s : Finset V) (z : V → K) (i : V) := if i ∈ s then z i else 1
  have step (i : V) (s : Finset V) (hs : i ∉ s) (z : V → K) :
      cut (insert i s) z = pin i (z i) * cut s z := by
    funext v
    by_cases hv : v = i
    · subst v; simp [cut,pin,hs]
    · simp [cut,pin,hv]
  have eq (s : Finset V) : f (cut s x) = g (cut s y) := by
    induction s using Finset.induction_on with
    | empty =>
      have zero (z : V → K) : cut ∅ z = 1 := by funext v; simp [cut]
      rw [zero,zero,map_one,map_one]
    | @insert i s hi ih =>
      rw [step i s hi,step i s hi,map_mul,map_mul,h i,ih]
  have full (z : V → K) : cut Finset.univ z = z := by funext v; simp [cut]
  simpa only [full] using eq Finset.univ

theorem assemble [Finite V] (f : V → K →* E)
    (comm : ∀ i j, i ≠ j → ∀ k l, f i k * f j l = f j l * f i k) :
    ∃ p : (V → K) →* E, ∀ i k, p (pin i k) = f i k := by
  letI := Fintype.ofFinite V
  have aux (s : Finset V) : ∃ p : (V → K) →* E,
      ∀ i k, p (pin i k) = if i ∈ s then f i k else 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨p,hp⟩ := ih
      have commute (x : V → K) (b : K) : f i b * p x = p x * f i b := by
        let q := ((MulAut.conj (f i b)).toMonoidHom).comp p
        have hq : ∀ j, q (pin j (x j)) = p (pin j (x j)) := by
          intro j
          change f i b * p (pin j (x j)) * (f i b)⁻¹ = _
          by_cases hj : j ∈ s
          · rw [hp,if_pos hj,comm i j (by rintro rfl; contradiction),mul_inv_cancel_right]
          · rw [hp,if_neg hj]; simp
        exact mul_inv_eq_iff_eq_mul.mp (compare_coordinates q p x x hq)
      refine ⟨MonoidHom.mk' (fun z => f i (z i) * p z) ?_,?_⟩
      · intro x y
        dsimp only
        rw [Pi.mul_apply,map_mul,map_mul,mul_assoc,← mul_assoc (f i (y i)),
          commute, mul_assoc,mul_assoc]
      · intro j k
        change f i (pin j k i) * p (pin j k) = _
        rw [hp]
        by_cases h : j = i
        · subst j; simp [pin,hi]
        · simp [pin,h,Ne.symm h]
  obtain ⟨p,hp⟩ := aux Finset.univ
  exact ⟨p,by simpa using hp⟩

theorem same_product_image [Finite V] (p q : (V → K) →* E)
    (h : ∀ i, Set.range (fun k => p (pin i k)) = Set.range (fun k => q (pin i k))) :
    Set.range p = Set.range q := by
  have sub (u v : (V → K) →* E)
      (e : ∀ i, Set.range (fun k => u (pin i k)) = Set.range (fun k => v (pin i k))) :
      Set.range u ⊆ Set.range v := by
    rintro _ ⟨x,rfl⟩
    have pick (i : V) : ∃ k, v (pin i k) = u (pin i (x i)) := by
      change u (pin i (x i)) ∈ Set.range (fun k => v (pin i k))
      rw [← e]
      exact ⟨x i,rfl⟩
    choose y hy using pick
    exact ⟨y,compare_coordinates v u y x hy⟩
  exact Set.Subset.antisymm (sub p q h) (sub q p (fun i => (h i).symm))

end PatternLift
end

#print axioms PatternLift.pin_comm
#print axioms PatternLift.compare_coordinates
#print axioms PatternLift.assemble
#print axioms PatternLift.same_product_image
