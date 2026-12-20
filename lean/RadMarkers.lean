import Mathlib.Data.List.Basic
import Mathlib.Tactic.Basic

/-! The combinatorics of the prefix code. Elements of Y are blocks.
A class of words is allowed to change a block to either color while
leaving the preceding blocks fixed and preserving the number of blocks. -/
namespace PatternLift
variable {Y : Type} (c : Y → Bool)

def Code : List Y → Prop
  | [] => False
  | [a] => c a = true
  | a::b::v => c a = false ∧ Code (b::v)

theorem code_extension {u : List Y} (h : Code c u) (v : List Y)
    (e : Code c (u ++ v)) : v = [] := by
  induction u with
  | nil => exact False.elim h
  | cons a u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => rfl
      | cons b w => simp [Code] at h; simp [Code,h] at e
    | cons b w =>
      change c a = false ∧ Code c (b::w) at h
      change c a = false ∧ Code c ((b::w) ++ v) at e
      exact ih h.2 e.2

theorem decode {u v : List Y} (hu : Code c u) (hv : Code c v)
    {r s : List Y} (e : u ++ r = v ++ s) : u = v ∧ r = s := by
  induction u generalizing v with
  | nil => exact False.elim hu
  | cons a u ih =>
    cases v with
    | nil => exact False.elim hv
    | cons b v =>
      obtain ⟨rfl,h⟩ := List.cons.inj e
      cases u with
      | nil =>
        cases v with
        | nil => exact ⟨rfl,h⟩
        | cons z v => simp [Code] at hu; simp [Code,hu] at hv
      | cons z u =>
        cases v with
        | nil => simp [Code] at hv; simp [Code,hv] at hu
        | cons t v =>
          change c a = false ∧ Code c (z::u) at hu
          change c a = false ∧ Code c (t::v) at hv
          obtain ⟨eq,d⟩ := ih hu.2 hv.2 h
          exact ⟨congrArg (List.cons a) eq,d⟩

def Covered (O : Set (List Y)) : Prop :=
  ∀ p a t, p ++ a::t ∈ O → ∀ b : Bool,
    ∃ y s, c y = b ∧ s.length = t.length ∧ p ++ y::s ∈ O

theorem every_orbit (O : Set (List Y)) (sat : Covered c O) (p v : List Y)
    (mem : p ++ v ∈ O) (len : 2 ≤ v.length) :
    ∃ u z, Code c u ∧ p ++ (u ++ [z]) ∈ O := by
  induction v using (measure (List.length (α := Y))).wf.induction generalizing p with
  | h v ih =>
    cases v with
    | nil => simp at len
    | cons a t =>
      cases t with
      | nil => simp at len
      | cons b w =>
        by_cases e : w = []
        · subst w
          obtain ⟨y,s,hc,le,hs⟩ := sat p a [b] mem true
          cases s with
          | nil => simp at le
          | cons z r =>
            have rz : r = [] := by simpa using le
            subst r
            exact ⟨[y],z,hc,hs⟩
        · obtain ⟨y,s,hc,le,hs⟩ := sat p a (b::w) mem false
          have pos := List.length_pos_of_ne_nil e
          have lt : s.length < (a::b::w).length := by rw [le]; simp
          have len' : 2 ≤ s.length := by rw [le,List.length_cons]; omega
          have mem' : (p ++ [y]) ++ s ∈ O := by simpa using hs
          obtain ⟨u,z,h,g⟩ := ih s lt (p ++ [y]) mem' len'
          refine ⟨y::u,z,?_,by simpa using g⟩
          cases u with
          | nil => exact False.elim h
          | cons x u => exact ⟨hc,h⟩

theorem displaced {u t : List Y} (hu : Code c u) (ht : Code c t)
    {w z : Y} (moved : w ≠ z) (r s : List Y) :
    u ++ w::r ≠ t ++ z::s := by
  intro eq
  exact moved (List.cons.inj (decode c hu ht eq).2).1

end PatternLift

#print axioms PatternLift.code_extension
#print axioms PatternLift.decode
#print axioms PatternLift.every_orbit
#print axioms PatternLift.displaced
