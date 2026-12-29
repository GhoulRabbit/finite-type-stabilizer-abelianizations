import RadAssembly
import RadSimultaneous

/-! Gluing along a finite quotient with permutation of the copies.
The hypotheses record precisely the normal form at a cut, the allowed
section transports and the location of the transversal defects. -/
noncomputable section
namespace PatternLift

variable {K H E V I J B F : Type}
  [Group K] [Group H] [Group E] [Group B] [Group F]

structure Cut (B F V : Type) [Group B] [Group F] (W : Frame K I J) where
  π : B →* F
  box : (V → K) →* B
  inj : Function.Injective box
  sectionRep : F → B
  proj : ∀ a, π (sectionRep a) = a
  below : ∀ z, π (box z) = 1
  covers : ∀ x, ∃ z, x = box z * sectionRep (π x)
  action : F → (V → K) →* (V → K)
  transport : ∀ a i, ∃ j, ∃ u ∈ W.A, ∀ k, action a (pin i k) = pin j (u k)
  conjugate : ∀ a z, sectionRep a * box z = box (action a z) * sectionRep a
  defect : ∀ a b, ∃ d, (∀ i, d i ∈ Marked W) ∧
    sectionRep a * sectionRep b = box d * sectionRep (a*b)

variable {W : Frame K I J} (T : Cut B F V W)

theorem glue (old : B →* E) (q : (V → K) →* E)
    (eqv : ∀ a z, old (T.sectionRep a) * q z = q (T.action a z) * old (T.sectionRep a))
    (agree : ∀ d, (∀ i, d i ∈ Marked W) → q d = old (T.box d)) :
    ∃ new : B →* E, (∀ a, new (T.sectionRep a) = old (T.sectionRep a)) ∧
      ∀ z, new (T.box z) = q z := by
  let f (x : B) := q (T.covers x).choose * old (T.sectionRep (T.π x))
  have eval (a : F) (z : V → K) : f (T.box z * T.sectionRep a) =
      q z * old (T.sectionRep a) := by
    have e : T.π (T.box z * T.sectionRep a) = a := by
      rw [map_mul,T.below,T.proj,one_mul]
    have hz := (T.covers (T.box z * T.sectionRep a)).choose_spec
    let z' := (T.covers (T.box z * T.sectionRep a)).choose
    change T.box z * T.sectionRep a = T.box z' * T.sectionRep (T.π (T.box z * T.sectionRep a)) at hz
    have eval' : T.box z * T.sectionRep a = T.box z' * T.sectionRep a :=
      hz.trans (congrArg (fun x => T.box z' * T.sectionRep x) e)
    have h : z' = z := (T.inj (mul_right_cancel eval')).symm
    change q z' * old (T.sectionRep (T.π (T.box z * T.sectionRep a))) = _
    rw [h,e]
  have mul (x y : B) : f (x*y) = f x * f y := by
    obtain ⟨z,hz⟩ := T.covers x
    obtain ⟨w,hw⟩ := T.covers y
    obtain ⟨d,hd,he⟩ := T.defect (T.π x) (T.π y)
    have eq : x*y = T.box (z * T.action (T.π x) w * d) * T.sectionRep (T.π x * T.π y) := by
      calc
        x*y = T.box z * (T.sectionRep (T.π x) * T.box w) * T.sectionRep (T.π y) := by
          rw [← mul_assoc,← hz, mul_assoc,← hw]
        _ = _ := by
          rw [T.conjugate,← mul_assoc,mul_assoc _ (T.sectionRep _),he,
            map_mul,map_mul,mul_assoc _ (T.box d)]
    have ex : f x = q z * old (T.sectionRep (T.π x)) :=
      (congrArg f hz).trans (eval _ _)
    have ey : f y = q w * old (T.sectionRep (T.π y)) :=
      (congrArg f hw).trans (eval _ _)
    rw [eq,eval,ex,ey,map_mul,map_mul,agree d hd,
      mul_assoc _ (old (T.box d)),← map_mul old,← he,map_mul old]
    rw [mul_assoc _ (old (T.sectionRep _)) (q w * _),← mul_assoc (old (T.sectionRep _)),eqv]
    simp only [mul_assoc]
  let p := MonoidHom.mk' f mul
  have hrep (a : F) : p (T.sectionRep a) = old (T.sectionRep a) := by
    simpa only [map_one,one_mul] using! eval a 1
  refine ⟨p,hrep,fun z => mul_right_cancel (b := old (T.sectionRep 1)) ?_⟩
  calc
    p (T.box z) * old (T.sectionRep 1) = p (T.box z * T.sectionRep 1) := by
      rw [map_mul,hrep]
    _ = q z * old (T.sectionRep 1) := eval _ _

end PatternLift
end

#print axioms PatternLift.glue
