import RadRestriction
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Perm

/-! Sections at fixed vertices give open subgroups of bounded index.
No abstract presentation or level transitivity is assumed. -/
noncomputable section
namespace PatternLift
open PatternCharacters.RegularTree
attribute [local instance] levelTopology
variable {X : Type} {P : Subgroup (Aut X)} {m : ℕ}

theorem localized (hm : level X (m+1) ≤ P) (a : fixThrough P m) (v : List X) :
    ∃ k : fixThrough P m, readSection k.val.val v = a.val.val ∧
      k.val ∈ fixThrough P (m+v.length) := by
  classical
  induction v with
  | nil => exact ⟨a,rfl,a.property⟩
  | cons x v ih =>
    obtain ⟨k,hk,lk⟩ := ih
    have ok := box_ok hm x k.val k.property
    let b : permitted P := ⟨box x k.val.val,ok⟩
    have high : b.val ∈ level X (m+v.length+1) := by
      apply (level_step _ _).mpr
      refine ⟨box_root _ _,?_⟩
      intro y
      change sectionAt (box x k.val.val) y ∈ _
      rw [box_sec]
      by_cases eq : y = x
      · simpa only [inside,ite_eq_left eq] using (show k.val.val ∈ level X (m+v.length) from lk)
      · simpa only [inside,ite_eq_right eq] using (level X (m+v.length)).one_mem
    refine ⟨⟨b,level_le (by omega : m ≤ m+v.length+1) high⟩,?_,?_⟩
    · change readSection (sectionAt (box x k.val.val) x) v = _
      simpa only [box_sec,inside,ite_eq_left rfl] using! hk
    · rw [List.length_cons,← Nat.add_assoc]
      exact high

def Fixed (P : Subgroup (Aut X)) (m : ℕ) (v : List X) :=
  ∀ a : fixThrough P m, act a.val.val v = v

def look {v : List X} (h : Fixed P m v) :
    fixThrough P m →* Equiv.Perm (Trunc X (m+1)) :=
  (restrictTo (m+1)).comp (MonoidHom.mk' (fun a : fixThrough P m => readSection a.val.val v)
    (by intro a b; exact (read_mul a.val.val b.val.val v).trans (by rw [h b])))

def localKernel {v : List X} (h : Fixed P m v) : Subgroup (permitted P) :=
  (look h).ker.map (fixThrough P m).subtype

theorem local_iff {v : List X} (h : Fixed P m v) (a : fixThrough P m) :
    a.val ∈ localKernel h ↔ readSection a.val.val v ∈ level X (m+1) := by
  have e : a.val ∈ localKernel h ↔ a ∈ (look h).ker := by
    constructor
    · rintro ⟨b,hb,hba⟩
      have eq : b = a := Subtype.ext hba
      exact eq ▸ hb
    · exact fun ha => ⟨a,ha,rfl⟩
  rw [e,← ker_restriction]
  rfl

theorem high_fixes {v : List X} (h : Fixed P m v) (a : fixThrough P m)
    (ha : a.val ∈ fixThrough P (m+1+v.length)) : a.val ∈ localKernel h := by
  apply (local_iff h a).mpr
  intro w hw
  have eq := (show a.val.val ∈ level X (m+1+v.length) from ha) (v ++ w)
    (by rw [List.length_append]; omega)
  rw [read_action,h a] at eq
  exact List.append_cancel_left eq

theorem local_open {v : List X} (h : Fixed P m v) :
    IsOpen (localKernel h : Set (permitted P)) := by
  intro a ha
  refine ⟨m+1+v.length,?_⟩
  intro b hb
  have hb' : (b⁻¹*a).val ∈ level X (m+1+v.length) := hb
  have e := high_fixes h ⟨b⁻¹*a,level_le (by omega : m ≤ m+1+v.length) hb'⟩ hb'
  change b⁻¹ * a ∈ localKernel h at e
  have c := (localKernel h).mul_mem e ((localKernel h).inv_mem ha)
  rw [mul_inv_cancel_right] at c
  simpa using (localKernel h).inv_mem c

theorem local_index [Finite X] {v : List X} (h : Fixed P m v) :
    (localKernel h).index ≤
      Nat.card (Equiv.Perm (Trunc X (m+1))) * (fixThrough P m).index := by
  let : Finite (Trunc X (m+1)) := finite_level_words _
  rw [localKernel,Subgroup.index_map_subtype,Subgroup.index_ker]
  exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective _ (Subtype.val_injective))

theorem local_distinct (hm : level X (m+1) ≤ P)
    (a : fixThrough P m) (ha : a.val ∉ fixThrough P (m+1))
    {v w : List X} (h : Fixed P m v) (k : Fixed P m w)
    (lt : v.length < w.length) : localKernel h ≠ localKernel k := by
  obtain ⟨b,sec,high⟩ := localized hm a w
  have mem := high_fixes h b
    (level_le (by omega : m+1+v.length ≤ m+w.length)
      (show b.val.val ∈ level X (m+w.length) from high))
  intro e
  rw [e, local_iff, sec] at mem
  exact ha mem

end PatternLift

#print axioms PatternLift.localized
#print axioms PatternLift.local_iff
#print axioms PatternLift.high_fixes
#print axioms PatternLift.local_open
#print axioms PatternLift.local_index
#print axioms PatternLift.local_distinct
