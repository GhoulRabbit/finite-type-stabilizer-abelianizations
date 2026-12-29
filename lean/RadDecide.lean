import RadGrowth

/-! A certificate of the final count, or of unbounded growth, obtained
by a pair of repeated supports and strict-increase sets. -/
namespace PatternLift
variable {I : Type} [Fintype I] (v : ℕ → I → ℕ)

theorem bounded_stop (f : ℕ → ℕ) (inc : Monotone f) (M : ℕ) (h : ∀ n, f n ≤ M) :
    ∃ n, ∀ m, n ≤ m → f m = f n := by
  by_contra! no
  have rise (a : ℕ) : ∃ b, f a < f b := by
    obtain ⟨b,e,d⟩ := no a
    exact ⟨b,lt_of_le_of_ne (inc e) (Ne.symm d)⟩
  have big (t : ℕ) : ∃ a, t ≤ f a := by
    induction t with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ t ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := rise a
      exact ⟨b,lt_of_le_of_lt ha hb⟩
  obtain ⟨a,ha⟩ := big (M+1)
  exact (Nat.not_succ_le_self M) (ha.trans (h a))

theorem count_test (inc : ∀ n i, v n i ≤ v (n+1) i)
    (P : I → List (List I)) (step : ∀ n i, v (n+1) i = poly (v n) (P i))
    {a b : ℕ} (lt : a < b) (same : profile v a = profile v b) (i : I) :
    ((∃ M, ∀ n, v n i ≤ M) ↔ v a i = v b i) ∧
    (v a i = v b i → ∀ n, a ≤ n → v n i = v a i) := by
  have mono : Monotone (fun n => v n i) := monotone_nat_of_le_succ fun n => inc n i
  have period (t : ℕ) : profile v (a+t) = profile v (b+t) := by
    induction t with
    | zero => exact same
    | succ t ih => exact profile_step v inc P step ih
  have rise (t : ℕ) : v (a+t) i < v (a+t+1) i ↔ v (b+t) i < v (b+t+1) i := by
    rw [← profile_mem,← profile_mem,period]
  have stop (e : v a i = v b i) (n : ℕ) (hn : a ≤ n) : v n i = v a i := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases low : n ≤ b
      · exact le_antisymm ((mono low).trans e.ge) (mono hn)
      · let t := n-b-1
        have r : n = b+t+1 := by dsimp [t]; omega
        have before := ih (b+t) (by omega) (by omega)
        have first := ih (a+t) (by omega) (by omega)
        have next := ih (a+t+1) (by omega) (by omega)
        have no : ¬ v (b+t) i < v (b+t+1) i := by
          rw [← rise,first,next]
          exact lt_irrefl _
        rw [r]
        exact (le_antisymm (le_of_not_gt no) (inc _ _)).trans before
  refine ⟨⟨?_,?_⟩,stop⟩
  · rintro ⟨M,h⟩
    obtain ⟨k,hk⟩ := bounded_stop (fun n => v n i) mono M h
    have back (j : ℕ) : ∀ n, a ≤ n → k ≤ n+j → v n i = v k i := by
      induction j with
      | zero => exact fun n _ gn => hk _ gn
      | succ j ih =>
        intro n hn gn
        obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
        have u := ih (b+t) (by omega) (by omega)
        have w := ih (b+t+1) (by omega) (by omega)
        have e := ih (a+t+1) (by omega) (by omega)
        have no : ¬ v (a+t) i < v (a+t+1) i := by
          rw [rise,u,w]
          exact lt_irrefl _
        exact (le_antisymm (inc _ _) (le_of_not_gt no)).trans e
    exact (back k a le_rfl (by omega)).trans (back k b lt.le (by omega)).symm
  · intro e
    refine ⟨v a i,fun n => ?_⟩
    rcases le_total n a with h | h
    · exact mono h
    · exact (stop e n h).le

end PatternLift

#print axioms PatternLift.bounded_stop
#print axioms PatternLift.count_test
