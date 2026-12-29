import RadMain
noncomputable section
open scoped BigOperators
namespace PatternCharacters

private theorem perm_act_inv {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a (a⁻¹ x) = x := a.apply_symm_apply x

private theorem perm_inv_act {Y : Type*} (a : Equiv.Perm Y) (x : Y) :
    a⁻¹ (a x) = x := a.symm_apply_apply x


namespace RegularTree

variable {X : Type}


/-! A second formulation with literal permutations of the truncated tree.
    An allowed group may contain unused permutations. -/

attribute [local instance] levelTopology topGroup

theorem read_action (a : Aut X) (v w : List X) :
    act a (v ++ w) = act a v ++ act (readSection a v) w := by
  induction v generalizing a with
  | nil => simp [readSection]
  | cons x v ih =>
    rw [List.cons_append,cons,cons a,ih,readSection,List.cons_append]

abbrev Trunc (X : Type) (D : ℕ) := {v : List X // v.length ≤ D}

def cut (D : ℕ) (a : Aut X) : Equiv.Perm (Trunc X D) where
  toFun v := ⟨act a v, (length_preserved a v).le.trans v.property⟩
  invFun v := ⟨act a⁻¹ v, (length_preserved a⁻¹ v).le.trans v.property⟩
  left_inv v := Subtype.ext (perm_inv_act (act a) v.val)
  right_inv v := Subtype.ext (perm_act_inv (act a) v.val)

def restrictTo (D : ℕ) : Aut X →* Equiv.Perm (Trunc X D) :=
  MonoidHom.mk' (cut D) fun _ _ => Equiv.Perm.ext fun _ => rfl

theorem ker_restriction (D : ℕ) : (restrictTo (X := X) D).ker = level X D := by
  ext a
  rw [MonoidHom.mem_ker]
  constructor
  · intro e v hv
    exact congrArg Subtype.val (DFunLike.congr_fun e (⟨v,hv⟩ : Trunc X D))
  · intro h
    exact Equiv.Perm.ext (fun v => Subtype.ext (h v.val v.property))

def patterns {D : ℕ} (P : Subgroup (Equiv.Perm (Trunc X D))) := P.comap (restrictTo D)

theorem patt_le {D : ℕ} (P : Subgroup (Equiv.Perm (Trunc X D))) :
    level X D ≤ patterns P := by
  intro a h
  rw [← ker_restriction,MonoidHom.mem_ker] at h
  change restrictTo D a ∈ P
  rw [h]
  exact P.one_mem

theorem follows {D : ℕ} (P : Subgroup (Equiv.Perm (Trunc X D))) (a : Aut X) :
    a ∈ permitted (patterns P) ↔
      ∀ v, restrictTo D (readSection a v) ∈ P := Iff.rfl


theorem depth_zero (P : Subgroup (Aut X)) : fixThrough P 0 = ⊤ := by
  apply top_unique
  intro a _ v hv
  have e : v = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hv)
  subst v
  exact act_nil _

variable [Finite X]

/-- Direct form for any finite set of letters and any pattern group
    of permutations of the vertices through depth D = m+1. -/
theorem pattern_exponent (m : ℕ) (P : Subgroup (Equiv.Perm (Trunc X (m+1)))) :
    ∃ E : ℕ, 0 < E ∧ ∀ z : TopologicalAbelianization (fixThrough (patterns P) m), z ^ E = 1 := by
  obtain ⟨E,hE,h⟩ := common_exponent (patt_le P)
  exact ⟨E,hE,h _ le_rfl⟩

theorem pattern_open (m : ℕ) (P : Subgroup (Equiv.Perm (Trunc X (m+1))))
    (H : Subgroup (permitted (patterns P))) (h : IsOpen (H : Set (permitted (patterns P)))) :
    ∃ E : ℕ, 0 < E ∧ ∀ z : TopologicalAbelianization H, z ^ E = 1 := by
  obtain ⟨n,hn⟩ := open_level H h
  have h' : level X (max n m + 1) ≤ patterns P :=
    le_trans (level_le (Nat.succ_le_succ (le_max_right n m))) (patt_le P)
  obtain ⟨E,hE,b⟩ := common_exponent h'
  exact ⟨E,hE,b H (fun _ hg => hn (level_le (le_max_left n m) hg))⟩

end RegularTree

end PatternCharacters
end

#print axioms PatternCharacters.RegularTree.read_action
#print axioms PatternCharacters.RegularTree.ker_restriction
#print axioms PatternCharacters.RegularTree.patt_le
#print axioms PatternCharacters.RegularTree.follows
#print axioms PatternCharacters.RegularTree.depth_zero
#print axioms PatternCharacters.RegularTree.pattern_exponent
#print axioms PatternCharacters.RegularTree.pattern_open
