import LibraryRoll

/-! The hardware need not report a SixStates index. Three continuation tests
recover it. Ties on the old input may be broken arbitrarily. -/

open Fourth Sixth.Response Seventh.Turn Eighth.Reserve
noncomputable section
namespace Ninth.Library

variable {A B D : Op}

open Ninth.Roll

variable {X Y : Op} {K : ℕ}

def recover (now : Bool) (one : Bool → Bool) (two : Bool) : State :=
  (!two, if one two then none else some (if now then two else !two))

theorem recover_exact (t : Triple) (now : Bool) (one : Bool → Bool) (two : Bool)
    (h0 : ok t now) (h1 : ∀ e, ok (shift t e) (one e))
    (h2 : ok (shift (shift t false) true) two) :
    recover now one two = live t := by
  rcases t with ⟨a,b,c⟩
  specialize h1 (!c)
  cases a <;> cases b <;> cases c <;> simp_all [shift,ok,recover,live]

/-- The caller supplies a past triple t, an incoming symbol d, and a target x.
The old prediction is made from t alone. After the update, only one address
crosses the cut. From it the device must supply one real lattice correction,
and remain capable of all required next predictions. The last test appends
false then true. -/
def JointTests (X Y : Op) (K : ℕ) : Prop :=
  ∃ (guess : Triple → Bool) (enc : Triple → Bool → Site → Fin K)
    (ans : Fin K → Site) (now : Fin K → Bool) (one : Fin K → Bool → Bool)
    (two : Fin K → Bool),
    (∀ t, ok t (guess t)) ∧ ∀ t d x,
      x - ans (enc t d x) ∈ (if guess t = d then Y else X).range ∧
      ok (shift t d) (now (enc t d x)) ∧
      (∀ e, ok (shift (shift t d) e) (one (enc t d x) e)) ∧
      ok (shift (shift (shift t d) false) true) (two (enc t d x))

theorem tests_of_combined (h : Combined X Y K) : JointTests X Y K := by
  obtain ⟨enc,read,ans,h⟩ := h
  refine ⟨fun t => predict (live t),fun t d x => enc (live t) d x,ans,
    fun i => predict (read i),fun i e => predict (move (read i) e),
    fun i => predict (move (move (read i) false) true),fun t => (runs t true).2,?_⟩
  intro t d x
  obtain ⟨hr,ha⟩ := h (live t) d x
  refine ⟨ha,?_⟩
  simp only [hr,(runs t d).1]
  refine ⟨(runs _ true).2,?_,?_⟩
  · intro e
    rw [(runs _ e).1]
    exact (runs _ true).2
  · rw [(runs _ false).1,(runs _ true).1]
    exact (runs _ true).2

theorem compulsory (q : State) (h : q.2 ≠ none) (b : Bool)
    (hb : ok (rep q) b) : b = predict q := by
  rcases q with ⟨c,_|a⟩
  · contradiction
  cases c <;> cases a <;> simp_all [ok,rep,predict]

theorem cost_witness (hyx : count Y ≤ count X) (q : State)
    (guess : Triple → Bool) (hg : ∀ t, ok t (guess t)) :
    ∃ t d, live (shift t d) = q ∧
      width (count X) (count Y) q ≤ count (if guess t = d then Y else X) := by
  cases hs : small q
  · obtain ⟨r,hr,hn,hr'⟩ := expensive_witness q hs
    refine ⟨rep r,q.1,?_,?_⟩
    · rw [← (runs _ _).1,represents,hr]
    · rw [compulsory r hr' _ (hg _),ite_eq_right hn]
      simp [width,hs]
  · obtain ⟨r,hr,_⟩ := sharp (A := 1) (B := 1) q
    refine ⟨rep r,q.1,?_,?_⟩
    · rw [← (runs _ _).1,represents,hr]
    · rw [width, ite_eq_left hs]
      split
      · exact le_rfl
      · exact hyx

theorem tests_lower (hy : 0 < count Y) (hyx : count Y ≤ count X)
    (h : JointTests X Y K) : 4 * count X + 2 * count Y ≤ K := by
  classical
  obtain ⟨guess,enc,ans,now,one,two,hg,h⟩ := h
  let read := fun i => recover (now i) (one i) (two i)
  have decoded (t : Triple) (d : Bool) (x : Site) : read (enc t d x) = live (shift t d) :=
    recover_exact _ _ _ _ (h t d x).2.1 (h t d x).2.2.1 (h t d x).2.2.2
  let fiber (q : State) := {i : Fin K // read i = q}
  have per (q : State) :
      width (count X) (count Y) q ≤ Fintype.card (fiber q) := by
    obtain ⟨t,d,hr,hw⟩ := cost_witness hyx q guess hg
    let a := if guess t = d then Y else X
    have hp : 0 < count a := by
      unfold a
      split
      · exact hy
      · exact hy.trans_le hyx
    let e := Fintype.equivFin (fiber q)
    apply hw.trans
    apply (cover_iff hp _).mp
    refine ⟨fun i => ans (e.symm i).val,?_⟩
    intro x
    let b : fiber q := ⟨enc t d x,(decoded _ _ _).trans hr⟩
    refine ⟨e b,?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (h t d x).1
  calc
    _ = Fintype.card (Jobs (count X) (count Y)) := (jobs_count _ _).symm
    _ = ∑ q : State, width (count X) (count Y) q := by
      rw [Fintype.card_sigma]
      simp
    _ ≤ ∑ q : State, Fintype.card (fiber q) := Finset.sum_le_sum (fun q _ => per q)
    _ = Fintype.card (Σ q, fiber q) := Fintype.card_sigma.symm
    _ = K := (Fintype.card_congr (Equiv.sigmaFiberEquiv read)).trans (Fintype.card_fin _)

/-- Sharp even when only continuation tests, not state labels, are required. -/
theorem joint_tests_iff (hy : 0 < count Y) (hyx : count Y ≤ count X) (K : ℕ) :
    JointTests X Y K ↔ 4 * count X + 2 * count Y ≤ K :=
  ⟨tests_lower hy hyx,fun h => tests_of_combined (library_upper hy hyx h)⟩

end Ninth.Library
