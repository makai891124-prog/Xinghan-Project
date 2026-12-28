import FifteenContactAsk

/-!
固定提问和看见回答再提问，最坏次数不同。
这里一次问题只能选一个伙伴，并读取接合后的一个真假值。
-/
namespace Xinghan.Marked.Contact

def lowerTests : List Kind := [.two (some .z),.two (some .a),.two (some .b)]
def upperTests : List Kind := [.one (some .z),.one (some .a),.one (some .b)]
def eight := Kind.three :: Kind.zero :: lowerTests ++ upperTests

def Known (c : Kind) (l : List Kind) :=
  ∀ d, (∀ q ∈ l, ask c q = ask d q) → c = d

def Identifies (l : List Kind) := ∀ c, Known c l

theorem must {c d q : Kind} {l : List Kind} (h : Known c l) (ne : c ≠ d)
    (only : ∀ t, t ≠ q → ask c t = ask d t) : q ∈ l := by
  apply Classical.byContradiction
  intro away
  exact ne (h d fun t m => only t (fun eq => away (eq ▸ m)))

theorem only_one (p : P) (q : Kind) (ne : q ≠ .one (some p)) :
    ask (.two none) q = ask (.two (some p)) q := by
  cases q with
  | one x =>
    have w : x ≠ some p := fun u => ne (u ▸ rfl)
    cases x with
    | none => rfl
    | some v =>
      have f : p ≠ v := fun e => w (congrArg some e.symm)
      simp [ask,level,pinned,f]
  | _ => rfl

theorem only_two (p : P) (q : Kind) (ne : q ≠ .two (some p)) :
    ask (.one none) q = ask (.one (some p)) q := by
  cases q with
  | two x =>
    have w : x ≠ some p := fun u => ne (u ▸ rfl)
    cases x with
    | none => rfl
    | some v =>
      have f : p ≠ v := fun e => w (congrArg some e.symm)
      simp [ask,level,pinned,f]
  | _ => rfl

theorem high_path {l : List Kind} (h : Known (.two none) l) :
    Kind.zero :: upperTests ⊆ l := by
  have k : Kind.zero ∈ l := by
    refine must (d:=.three) h (by decide) ?_
    intro t
    cases t <;> simp [ask,level,pinned]
  have e (p : P) : Kind.one (some p) ∈ l := must h (by intro w; cases w) (only_one p)
  simp [upperTests,List.cons_subset,k,e]

theorem low_path {l : List Kind} (h : Known (.one none) l) :
    lowerTests ⊆ l := by
  have e (p : P) : Kind.two (some p) ∈ l := must h (by intro w; cases w) (only_two p)
  simp [lowerTests,List.cons_subset,e]

theorem fixed_lower {l : List Kind} (h : Identifies l) : 8 ≤ l.length := by
  have z0 : Kind.three ∈ l := by
    refine must (d:=.zero) (h .silent) (by decide) ?_
    intro t
    cases t <;> simp [ask,level,pinned]
  have hi := high_path (h _)
  have lo := low_path (h _)
  have cover : eight ⊆ l := by
    intro p m
    simp only [eight,List.mem_append,List.mem_cons] at m
    rcases m with (rfl|rfl|s)|s
    · exact z0
    · exact hi List.mem_cons_self
    · exact lo s
    exact hi (List.mem_cons_of_mem _ s)
  have nd : eight.Nodup := by decide
  exact nd.length_le_of_subset cover

theorem adaptive_lower (q : Kind) {u v : List Kind}
    (hi : Known (.two none) (q::u)) (lo : Known (.one none) (q::v)) :
    4 ≤ u.length ∨ 4 ≤ v.length := by
  have l := low_path lo
  have r := high_path hi
  by_cases e : q ∈ Kind.zero :: upperTests
  · right
    obtain ⟨w,hq⟩ : ∃ w, ask (.one none) q = ask (.two w) q := by
      simp only [upperTests,List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with rfl|rfl|rfl|rfl
      · exact ⟨none,rfl⟩
      · exact ⟨some .z,rfl⟩
      · exact ⟨some .a,rfl⟩
      exact ⟨some .b,rfl⟩
    have sub : lowerTests ⊆ v := by
      intro t m
      rcases List.mem_cons.mp (l m) with rfl|g
      · have bad : ¬∃ x ∈ lowerTests, x ∈ Kind.zero :: upperTests := by
          simp [lowerTests,upperTests]
        exact (bad ⟨t,m,e⟩).elim
      exact g
    have someOther : ∃ t ∈ v, t ∉ lowerTests := by
      apply Classical.byContradiction
      intro no
      have eq : Kind.one none = Kind.two w := by
        apply lo
        intro t m
        rcases List.mem_cons.mp m with rfl|k
        · exact hq
        have y : t ∈ lowerTests := Classical.byContradiction fun ne => no ⟨t,k,ne⟩
        simp only [lowerTests,List.mem_cons,List.not_mem_nil,or_false] at y
        rcases y with rfl|rfl|rfl <;> rfl
      cases eq
    obtain ⟨t,m,off⟩ := someOther
    have uniq : (t::lowerTests).Nodup := List.nodup_cons.mpr ⟨off,by decide⟩
    exact uniq.length_le_of_subset (List.cons_subset.mpr ⟨m,sub⟩)
  left
  have sub : Kind.zero :: upperTests ⊆ u := by
    intro t m
    rcases List.mem_cons.mp (r m) with rfl|x
    · exact (e m).elim
    exact x
  have nd : (Kind.zero :: upperTests).Nodup := by decide
  exact nd.length_le_of_subset sub

theorem low_restrict (c : Kind) (h : ask c (.one none) = false) :
    (behavior c).high = False ∧ (behavior c).second = (fun _ => False) := by
  cases c <;> simp [ask,level,pinned,behavior] at h ⊢

theorem high_restrict (c : Kind) (h : ask c (.one none) = true) :
    (behavior c).base = True ∧ (behavior c).first = (fun _ => True) := by
  cases c <;> simp [ask,level,pinned,behavior] at h ⊢

theorem fixed_read {c d : Kind}
    (high : ask c .zero = ask d .zero)
    (second : ∀ p, ask c (.one (some p)) = ask d (.one (some p)))
    (first : ∀ p, ask c (.two (some p)) = ask d (.two (some p)))
    (base : ask c .three = ask d .three) : c = d := by
  have x : (behavior c).high = (behavior d).high :=
    propext (by rw [← prompt_zero,← prompt_zero,high])
  have y : (behavior c).second = (behavior d).second :=
    funext fun p => propext (by rw [← prompt_one,← prompt_one,second])
  have u : (behavior c).first = (behavior d).first :=
    funext fun p => propext (by rw [← prompt_two,← prompt_two,first])
  have t : (behavior c).base = (behavior d).base :=
    propext (by rw [← prompt_three,← prompt_three,base])
  have eq : behavior c = behavior d := by
    generalize behavior c = v at *
    generalize behavior d = w at *
    cases v
    cases w
    simp_all only
  exact (unique c).symm.trans ((congrArg decode eq).trans (unique d))

theorem fixed_upper : Identifies eight := by
  intro c d h
  exact fixed_read (h _ (by decide))
    (fun p => h _ (by cases p <;> decide)) (fun p => h _ (by cases p <;> decide))
    (h _ (by decide))

def run (c : Kind) :=
  Kind.one none :: (if ask c (.one none) then Kind.zero :: upperTests else Kind.three :: lowerTests)

theorem five (c : Kind) : (run c).length = 5 := by
  unfold run
  split <;> rfl

theorem bit_same {x y : Bool} (h : x = true ↔ y = true) : x=y := by
  revert h
  cases x <;> cases y <;> decide

theorem adaptive_upper (c : Kind) : Known c (run c) := by
  intro d h
  have e := h _ List.mem_cons_self
  unfold run at h
  cases a₀ : ask c (.one none) with
  | false =>
    have m := low_restrict c a₀
    have u := low_restrict d (e.symm.trans a₀)
    rw [a₀] at h
    apply fixed_read
    · exact bit_same (by rw [prompt_zero,prompt_zero,m.1,u.1])
    · intro p
      exact bit_same (by rw [prompt_one,prompt_one,m.2,u.2])
    · intro p
      exact h _ (by cases p <;> decide)
    exact h _ (by decide)
  | true =>
    have m := high_restrict c a₀
    have u := high_restrict d (e.symm.trans a₀)
    rw [a₀] at h
    apply fixed_read
    · exact h _ (by decide)
    · intro p
      exact h _ (by cases p <;> decide)
    · intro p
      exact bit_same (by rw [prompt_two,prompt_two,m.2,u.2])
    exact bit_same (by rw [prompt_three,prompt_three,m.1,u.1])

end Xinghan.Marked.Contact
