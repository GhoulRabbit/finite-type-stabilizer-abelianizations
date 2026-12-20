import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Group

/-! A finite signature for homomorphisms, including all transport loops.
The subgroup of automorphisms acts on the kernel K.  Its elements reduce
to a finite list up to inner automorphisms from the marked subgroup.
Neither K nor the transport group is required to be finite. -/
noncomputable section
namespace PatternLift

variable {K H I J : Type} [Group K] [Group H]

structure Frame (K I J : Type) [Group K] where
  mark : I → K
  A : Subgroup (MulAut K)
  rep : J → MulAut K
  invariant : ∀ a ∈ A, ∀ k ∈ Subgroup.closure (Set.range mark),
    a k ∈ Subgroup.closure (Set.range mark)
  reduce : ∀ a ∈ A, ∃ j t, t ∈ Subgroup.closure (Set.range mark) ∧
    ∀ k, a k = t * rep j k * t⁻¹

def Marked (W : Frame K I J) := Subgroup.closure (Set.range W.mark)

abbrev Record (I J H : Type) := Set H × (I → H) × (J → Set (H × H))

def stamp (W : Frame K I J) (f : K →* H) : Record I J H :=
  (Set.range f, fun i => f (W.mark i), fun j => Set.range fun k => (f k, f (W.rep j k)))

theorem same_range (W : Frame K I J) {f g : K →* H} (e : stamp W f = stamp W g) :
    Set.range f = Set.range g := congrArg Prod.fst e

theorem same_marked (W : Frame K I J) {f g : K →* H} (e : stamp W f = stamp W g)
    (k : K) (hk : k ∈ Marked W) : f k = g k := by
  have h : (fun i => f (W.mark i)) = fun i => g (W.mark i) :=
    congrArg (fun q => q.2.1) e
  induction hk using Subgroup.closure_induction with
  | mem _ hx => obtain ⟨i,rfl⟩ := hx; exact congrFun h i
  | one => simp
  | mul _ _ _ _ hx hy => rw [map_mul,map_mul,hx,hy]
  | inv _ _ hx => rw [map_inv,map_inv,hx]

theorem same_loop (W : Frame K I J) {f g : K →* H} (e : stamp W f = stamp W g)
    (a : MulAut K) (ha : a ∈ W.A) (b : MulAut H)
    (h : ∀ k, f (a k) = b (f k)) : ∀ k, g (a k) = b (g k) := by
  obtain ⟨j,t,ht,he⟩ := W.reduce a ha
  intro k
  have e' : Set.range (fun z => (f z, f (W.rep j z))) =
      Set.range (fun z => (g z, g (W.rep j z))) :=
    congrArg (fun q => q.2.2 j) e
  obtain ⟨z,hz⟩ := (show (g k,g (W.rep j k)) ∈
      Set.range (fun v => (f v,f (W.rep j v))) from e'.symm ▸ ⟨k,rfl⟩)
  have h1 : f z = g k := congrArg Prod.fst hz
  have h2 : f (W.rep j z) = g (W.rep j k) := congrArg Prod.snd hz
  have eq := h z
  rw [he,map_mul,map_mul,map_inv,h1,h2,same_marked W e t ht] at eq
  rw [he,map_mul,map_mul,map_inv]
  exact eq

def Cuts (L : ℕ → Subgroup K) (n : ℕ) (f : K →* H) : Prop :=
  ∀ k ∈ L n, f k = 1

/-- A finite signature gives a depth independent of the input map.
Effectivity needs the one-level recurrence, dealt with separately. -/
theorem bounded_records [Finite I] [Finite J] [Finite H]
    (W : Frame K I J) (L : ℕ → Subgroup K) (dec : Antitone L) :
    ∃ c : ℕ, ∀ f : K →* H, (∃ n, Cuts L n f) →
      ∃ g : K →* H, Cuts L c g ∧ stamp W f = stamp W g := by
  classical
  let S := {s : Record I J H // ∃ n, ∃ g : K →* H, Cuts L n g ∧ s = stamp W g}
  have pick : ∀ s : S, ∃ n, ∃ g : K →* H, Cuts L n g ∧ s.val = stamp W g :=
    fun s => s.property
  let n : S → ℕ := fun s => (pick s).choose
  obtain ⟨c,hc⟩ := (Set.finite_range n).bddAbove
  refine ⟨c,?_⟩
  rintro f ⟨d,hd⟩
  let s : S := ⟨stamp W f,d,f,hd,rfl⟩
  obtain ⟨g,hg,he⟩ := (pick s).choose_spec
  have hle : n s ≤ c := hc (Set.mem_range_self s)
  exact ⟨g, fun k hk => hg k (dec hle hk),he⟩

end PatternLift
end

#print axioms PatternLift.same_range
#print axioms PatternLift.same_marked
#print axioms PatternLift.same_loop
#print axioms PatternLift.bounded_records
