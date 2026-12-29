import RadPattern
noncomputable section
open scoped BigOperators
namespace PatternCharacters

namespace RegularTree

variable {X : Type}


variable {P : Subgroup (Aut X)}

def ball (n : ℕ) (a : permitted P) := {b | b⁻¹ * a ∈ fixThrough P n}

theorem center (n : ℕ) (a : permitted P) : a ∈ ball n a := by
  change a⁻¹ * a ∈ fixThrough P n
  rw [inv_mul_cancel]
  exact (fixThrough P n).one_mem

theorem small_ball (a : permitted P) {m n : ℕ} (hm : m ≤ n) :
    ball n a ⊆ ball m a :=
  fun _ hb => level_le hm hb

/-- The level topology, with cosets of pointwise stabilizers as a basis. -/
@[instance_reducible] def levelTopology (P : Subgroup (Aut X)) : TopologicalSpace (permitted P) where
  IsOpen s := ∀ a ∈ s, ∃ n, ball n a ⊆ s
  isOpen_univ := fun _ _ => ⟨0,Set.subset_univ _⟩
  isOpen_inter := by
    rintro s t hs ht a ⟨ha,ha'⟩
    obtain ⟨m,hm⟩ := hs a ha
    obtain ⟨n,hn⟩ := ht a ha'
    exact ⟨max m n,Set.subset_inter ((small_ball a (le_max_left m n)).trans hm)
      ((small_ball a (le_max_right m n)).trans hn)⟩
  isOpen_sUnion := by
    rintro s hs a ⟨t,ht,ha⟩
    obtain ⟨n,hn⟩ := hs t ht a ha
    exact ⟨n,hn.trans (Set.subset_sUnion_of_mem ht)⟩

attribute [local instance] levelTopology

theorem ball_open (n : ℕ) (a : permitted P) : IsOpen (ball n a) := by
  intro b hb
  refine ⟨n,?_⟩
  intro c hc
  have t : c⁻¹ * b * (b⁻¹ * a) ∈ fixThrough P n := (fixThrough P n).mul_mem hc hb
  rw [mul_assoc,mul_inv_cancel_left] at t
  exact t

theorem open_iff (s : Set (permitted P)) :
    IsOpen s ↔ ∀ a ∈ s, ∃ n, ball n a ⊆ s := Iff.rfl

theorem contInv (P : Subgroup (Aut X)) : ContinuousInv (permitted P) := by
  constructor
  apply continuous_def.mpr
  intro s hs
  apply (open_iff _).mpr
  intro a ha
  obtain ⟨n,hn⟩ := (open_iff s).mp hs a⁻¹ ha
  refine ⟨n,?_⟩
  intro b hb
  apply hn
  change (b⁻¹)⁻¹ * a⁻¹ ∈ fixThrough P n
  have h := (fix_normal P n).conj_mem _ ((fixThrough P n).inv_mem
    (show b⁻¹ * a ∈ fixThrough P n from hb)) b
  simpa [mul_assoc] using h

theorem contMul (P : Subgroup (Aut X)) : ContinuousMul (permitted P) := by
  constructor
  apply continuous_def.mpr
  intro s hs
  apply isOpen_iff_forall_mem_open.mpr
  rintro ⟨a,b⟩ hab
  obtain ⟨n,hn⟩ := (open_iff s).mp hs (a*b) hab
  refine ⟨ball n a ×ˢ ball n b,?_,(ball_open _ _).prod (ball_open _ _),center n a,center n b⟩
  rintro ⟨c,d⟩ ⟨hc,hd⟩
  apply hn
  change (c*d)⁻¹ * (a*b) ∈ fixThrough P n
  have h := (fix_normal P n).conj_mem' (c⁻¹*a) hc b
  rw [show (c*d)⁻¹ * (a*b) = (d⁻¹*b) * (b⁻¹ * (c⁻¹*a) * b) by group]
  exact (fixThrough P n).mul_mem hd h

theorem topGroup (P : Subgroup (Aut X)) : IsTopologicalGroup (permitted P) := by
  let := contMul P
  let := contInv P
  constructor

attribute [local instance] topGroup

theorem fix_open (P : Subgroup (Aut X)) (n : ℕ) :
    IsOpen ((fixThrough P n) : Set (permitted P)) := by
  intro a ha
  refine ⟨n,?_⟩
  intro b hb
  have h := (fixThrough P n).mul_mem (show b⁻¹ * a ∈ fixThrough P n from hb)
    ((fixThrough P n).inv_mem ha)
  rw [mul_inv_cancel_right] at h
  simpa using (fixThrough P n).inv_mem h

theorem open_level (H : Subgroup (permitted P)) (h : IsOpen (H : Set (permitted P))) :
    ∃ n, fixThrough P n ≤ H := by
  obtain ⟨n,hn⟩ := (open_iff _).mp h 1 H.one_mem
  refine ⟨n,?_⟩
  intro g hg
  apply hn
  change g⁻¹ * 1 ∈ fixThrough P n
  rw [mul_one]
  exact (fixThrough P n).inv_mem hg

theorem in_closed_derived (H : Subgroup (permitted P)) (g : H)
    (h : ∀ n, ∃ d ∈ commutator H, (↑(d⁻¹ * g) : permitted P) ∈ fixThrough P n) :
    g ∈ (commutator H).topologicalClosure := by
  change g ∈ closure (commutator H : Set H)
  apply mem_closure_iff.mpr
  intro s hs hg
  obtain ⟨u,hu,rfl⟩ := isOpen_induced_iff.mp hs
  obtain ⟨n,hn⟩ := (open_iff _).mp hu g.val hg
  obtain ⟨d,hd,hm⟩ := h n
  exact ⟨d,hn (show d.val ∈ ball n g.val from hm),hd⟩

end RegularTree

end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.center
#print axioms PatternCharacters.RegularTree.small_ball
#print axioms PatternCharacters.RegularTree.ball_open
#print axioms PatternCharacters.RegularTree.open_iff
#print axioms PatternCharacters.RegularTree.contInv
#print axioms PatternCharacters.RegularTree.contMul
#print axioms PatternCharacters.RegularTree.topGroup
#print axioms PatternCharacters.RegularTree.fix_open
#print axioms PatternCharacters.RegularTree.open_level
#print axioms PatternCharacters.RegularTree.in_closed_derived
