import FifteenGuard

/-!
有限面坐标证书。先用新面逐个接入的顺序对任意二值输入积分，
再用三岔口的偶性补齐所有边。假设只含有限列表检验，
不用给定所有偶子图，不用预先求出一种合法三色。
-/

namespace Xinghan.Marked.Forecast

variable {E F : Type} {side : E → F × F} {fs : List (Star E)}

section Forest
variable [DecidableEq F]

/-- Give each tree edge the orientation (parent, child). Read from the tail. -/
def forest (side : E → F × F) : List E → Bool
  | [] => true
  | i :: rest =>
    let v := (side i).2
    forest side rest && decide ((side i).1 ≠ v) &&
      rest.all fun j => decide ((side j).1 ≠ v) && decide ((side j).2 ≠ v)

theorem integrate (p : E → Bool) {es : List E} (h : forest side es = true) :
    ∃ f : F → Bool, ∀ i ∈ es, p i = mark side f i := by
  induction es with
  | nil => exact ⟨fun _ => false,by simp⟩
  | cons i rest ih =>
    simp only [forest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    obtain ⟨f,hf⟩ := ih h.1.1
    let g (w : F) := if w = (side i).2 then f (side i).1 ^^ p i else f w
    refine ⟨g,?_⟩
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · simp [mark,g,h.1.2]
    obtain ⟨u,v⟩ := h.2 j m
    simpa [mark,g,u,v] using hf j m

def touches (f : F) (s : F × F) : Bool := decide (s.1 = f) || decide (s.2 = f)

def common (s t : F × F) : F := if touches s.1 t then s.1 else s.2

def between (s : F × F) (u v : F) : Bool := decide (s = (u,v) ∨ s = (v,u))

def triangle (side : E → F × F) (t : Star E) : Bool :=
  let a := side t.1
  let b := side t.2.1
  let c := side t.2.2
  let x := common a b
  let y := common b c
  let z := common c a
  between a z x && between b x y && between c y z

theorem triangle_ok {t : Star E} (h : triangle side t = true) (f : F → Bool) :
    (mark side f t.1 ^^ mark side f t.2.1 ^^ mark side f t.2.2) = false := by
  let x := common (side t.1) (side t.2.1)
  let y := common (side t.2.1) (side t.2.2)
  let z := common (side t.2.2) (side t.1)
  simp only [triangle,Bool.and_eq_true,between,decide_eq_true_eq] at h
  have a : Joins side t.1 z x := h.1.1
  have b : Joins side t.2.1 x y := h.1.2
  have c : Joins side t.2.2 y z := h.2
  rw [read a,read b,read c]
  cases f x <;> cases f y <;> cases f z <;> rfl

theorem sound_of_test (h : fs.all (triangle side) = true) :
    ∀ f, EvenAt fs (mark side f) :=
  fun f t m => triangle_ok (List.all_eq_true.mp h t m) f

end Forest

section Spread

def Fixed (p : E → Bool) (es : List E) := ∀ i ∈ es, p i = false

variable [DecidableEq E]

def enter (fs : List (Star E)) (t : Star E) (es : List E) : Bool :=
  decide (t ∈ fs) && decide
    ((t.1 ∈ es ∧ t.2.1 ∈ es) ∨ (t.2.1 ∈ es ∧ t.2.2 ∈ es) ∨ (t.2.2 ∈ es ∧ t.1 ∈ es))

def spread (fs : List (Star E)) : List E → List (Star E) → List E
  | es, [] => es
  | es, t :: tail =>
    if enter fs t es then spread fs (t.1 :: t.2.1 :: t.2.2 :: es) tail
    else spread fs es tail

theorem spread_ok {p : E → Bool} (h : EvenAt fs p) {es : List E} (ready : Fixed p es)
    (seq : List (Star E)) : Fixed p (spread fs es seq) := by
  induction seq generalizing es with
  | nil => exact ready
  | cons t ts ih =>
    rw [spread]
    split
    next step =>
      apply ih
      simp only [enter,Bool.and_eq_true,decide_eq_true_eq] at step
      have e := h t step.1
      have forced : p t.1 = false ∧ p t.2.1 = false ∧ p t.2.2 = false := by
        rcases step.2 with k|k|k
        · simp [ready _ k.1,ready _ k.2] at e
          exact ⟨ready _ k.1,ready _ k.2,e⟩
        · simp [ready _ k.1,ready _ k.2] at e
          exact ⟨e,ready _ k.1,ready _ k.2⟩
        · simp [ready _ k.1,ready _ k.2] at e
          exact ⟨ready _ k.2,e,ready _ k.1⟩
      intro i m
      simp only [List.mem_cons] at m
      rcases m with rfl|rfl|rfl|m
      · exact forced.1
      · exact forced.2.1
      · exact forced.2.2
      exact ready _ m
    exact ih ready

variable [DecidableEq F]

def tested (fs : List (Star E)) (side : E → F × F) (es : List E)
    (seq : List (Star E)) : Bool :=
  fs.all (triangle side) && forest side es &&
    (edges fs).all fun i => decide (i ∈ spread fs es seq)

theorem tested_ok {es : List E} {seq : List (Star E)} (ok : tested fs side es seq = true) :
    Atlas fs side := by
  simp only [tested,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  have tr := sound_of_test (List.all_eq_true.mpr ok.1.1)
  refine ⟨tr,?_⟩
  intro p h
  obtain ⟨f,hf⟩ := integrate p ok.1.2
  have ready : Fixed (fun i => p i ^^ mark side f i) es := by
    intro i m
    simp [hf i m]
  refine ⟨f,?_⟩
  intro i m
  have r := spread_ok (xor_even h (tr f)) ready seq i (ok.2 i m)
  change (p i ^^ mark side f i) = false at r
  revert r
  cases p i <;> cases mark side f i <;> decide

end Spread

variable [DecidableEq F]

def distinct (fs : List (Star E)) (side : E → F × F) :=
  (edges fs).all fun i => decide ((side i).1 ≠ (side i).2)

theorem bridgeless (chart : Atlas fs side) (diff : distinct fs side = true) :
    NoBridge fs := by
  intro i m
  exact (lit_iff m chart).mpr (of_decide_eq_true (List.all_eq_true.mp diff _ m))

section
variable [DecidableEq E] {u v x : F} {e a b c d : E} {t : List (Star E)}

def table (t : List (Star E)) (side : E → F × F) (u v : F) (bad : List E) : Bool :=
  bad.all (fun i => decide (i ∈ edges t)) &&
    (edges t).all fun i => decide (between (side i) u v = decide (i ∈ bad))

def Shows (t : List (Star E)) (a b c d : E) (bad : List E) : Prop :=
  ∀ i, i ∈ bad ↔ i ∈ edges t ∧
    ¬ Lit (onNames (stitch a b c d) t) (stitch a b c d i)

theorem certify {es bad : List E} {seq : List (Star E)} (ports : Ports e a b c d t)
    (test : tested (rung e a b c d t) side es seq = true)
    (diff : distinct (rung e a b c d t) side = true)
    (l : between (side a) x u = true) (r : between (side d) x v = true)
    (h : table t side u v bad = true) :
    NoBridge (rung e a b c d t) ∧ Shows t a b c d bad := by
  have chart := tested_ok test
  have old := bridgeless chart diff
  have ha : Joins side a x u := by unfold Joins; exact of_decide_eq_true l
  have hd : Joins side d x v := by unfold Joins; exact of_decide_eq_true r
  simp only [table,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨old,?_⟩
  intro i
  have eq (m : i ∈ edges t) :
      Lit (onNames (stitch a b c d) t) (stitch a b c d i) ↔ i ∉ bad := by
    rw [predict ports m old chart ha hd]
    have w := h.2 i m
    simp only [between,decide_eq_decide] at w
    unfold Joins
    exact not_congr w
  constructor
  · intro k
    exact ⟨h.1 i k,fun ok => (eq (h.1 i k)).mp ok k⟩
  rintro ⟨m,n⟩
  exact Classical.byContradiction fun k => n ((eq m).mpr k)

end

end Xinghan.Marked.Forecast
