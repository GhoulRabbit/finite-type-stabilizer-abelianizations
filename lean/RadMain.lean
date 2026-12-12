import RadTopology
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
noncomputable section
open scoped BigOperators
namespace PatternCharacters

namespace RegularTree

variable {X : Type}


attribute [local instance] levelTopology topGroup


/-- Use the group of restrictions through depth m+1 for the pattern
    group. No assumption that all its patterns occur is used. -/
def pull (m : ℕ) (P : Subgroup (Aut X ⧸ level X (m+1))) : Subgroup (Aut X) :=
  P.comap (QuotientGroup.mk' _)

theorem pull_contains (m : ℕ) (P : Subgroup (Aut X ⧸ level X (m+1))) :
    level X (m+1) ≤ pull m P := by
  intro g hg
  change (QuotientGroup.mk' (level X (m+1))) g ∈ P
  rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg]
  exact P.one_mem

variable [Finite X]

/-- A single exponent for all subgroups containing a fixed deep level.
    The quotient uses the closure of the derived subgroup. -/
theorem common_exponent {P : Subgroup (Aut X)} {m : ℕ} (hm : level X (m+1) ≤ P) :
    ∃ E : ℕ, 0 < E ∧ ∀ H : Subgroup (permitted P), fixThrough P m ≤ H →
      ∀ z : TopologicalAbelianization H, z ^ E = 1 := by
  obtain ⟨E,hE,h⟩ := finite_type_power hm
  refine ⟨E,hE,?_⟩
  intro H hH z
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  rw [← QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (in_closed_derived H _ (h H hH g))

/-- Every open subgroup of every group of finite type. -/
theorem open_abelianization (m : ℕ) (P : Subgroup (Aut X ⧸ level X (m+1)))
    (H : Subgroup (permitted (pull m P))) (ho : IsOpen (H : Set (permitted (pull m P)))) :
    ∃ E : ℕ, 0 < E ∧ ∀ z : TopologicalAbelianization H, z ^ E = 1 := by
  obtain ⟨n,hn⟩ := open_level H ho
  have h : level X (max n m + 1) ≤ pull m P :=
    le_trans (level_le (Nat.succ_le_succ (le_max_right n m))) (pull_contains m P)
  obtain ⟨E,hE,b⟩ := common_exponent h
  exact ⟨E,hE,b H (fun _ hg => hn (level_le (le_max_left n m) hg))⟩

/-- Radi's Conjecture 2 with D = m+1, strengthened to a common exponent. -/
theorem stabilizer_exponent (m : ℕ) (P : Subgroup (Aut X ⧸ level X (m+1))) :
    ∃ E : ℕ, 0 < E ∧ ∀ z : TopologicalAbelianization (fixThrough (pull m P) m), z ^ E = 1 :=
  open_abelianization m P _ (fix_open _ m)

theorem radi (m : ℕ) (P : Subgroup (Aut X ⧸ level X (m+1))) :
    ∀ z : TopologicalAbelianization (fixThrough (pull m P) m), IsOfFinOrder z := by
  obtain ⟨E,hE,h⟩ := stabilizer_exponent m P
  intro z
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨E,hE,h z⟩

end RegularTree

end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.pull_contains
#print axioms PatternCharacters.RegularTree.common_exponent
#print axioms PatternCharacters.RegularTree.open_abelianization
#print axioms PatternCharacters.RegularTree.stabilizer_exponent
#print axioms PatternCharacters.RegularTree.radi
