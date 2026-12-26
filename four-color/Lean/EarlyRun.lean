import TwinOrbit
import FiberGlue

/-!
# 一次局部五步试验

固定原始五圈的起读位置 p 与色名 f。每一步在当前着色重算分量，
然后改读位置和色名。只在检验连续受阻的前缀上断言预期读数正确。
不假设全图无法补色，也不预设边界上的动力学为置换。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction (Graph Supports cut)
open Xinghan.Shadow (Seat Ink Chart tau raw)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Two)
open Classical

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {o : Seat} {f : Ink → Color} {c : V → Color} {n : Nat} {u : V}

def turn : Nat → Seat
  | 0 => p
  | n+1 => jump (turn n)

def paletteAt (f : Ink → Color) : Nat → Ink → Color
  | 0 => f
  | n+1 => paletteAt f n ∘ tau

noncomputable def run5 (G : Graph V) (v : V) (x : Seat → V) (f : Ink → Color) (c : V → Color) :
    Nat → V → Color
  | 0 => c
  | n+1 => move G v x (turn n) (paletteAt f n) (run5 G v x f c n)

def Stuck5 (G : Graph V) (v : V) (x : Seat → V) (f : Ink → Color) (c : V → Color) :=
  ∀ i, i < 5 → BitFiber.Jam (cut G v).edge (pos x (turn i)) (run5 G v x f c i) (run5 G v x f c i)

theorem run5_good (hc : Good G v c) (x : Seat → V) (f : Ink → Color) (n : Nat) :
    Good G v (run5 G v x f c n) := by
  induction n with
  | zero => exact hc
  | succ _ ih => exact move_good ih _ _ _

theorem jam_separates (w : Wheel G v x) (ch : Chart (c ∘ x) o f)
    (jam : BitFiber.Jam (cut G v).edge (pos x o) c c) :
    ¬ Block G v x o f c (pos x o s) := by
  let y := pos x o
  have seen (i) : c (y i) = f (raw i) := ch.read i
  have hd : Kempe.Distinct c (y p) (y q) (y s) (y t) := by
    constructor <;> rw [seen,seen] <;> exact fun h => nomatch ch.separate h
  have a := w.view o
  have nd : [y p,y q,y r,y s,y t].Nodup := a.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨_,pr,ps,_⟩,⟨_,qs,qt⟩,⟨_,rt⟩,_⟩ := nd
  have sep := Reduction.five_noncrossing w.planar (a.spoke p) (a.spoke q) (a.spoke r)
    (a.spoke s) (a.spoke t) (a.ring p) (a.ring q) (a.ring r) (a.ring s) (a.ring t)
    pr ps qs qt rt
  intro touch
  apply sep
  refine Kempe.opposed_links_disjoint hd ?_ jam.2.1
  rw [seen,seen]
  exact touch

theorem run5_chart (w : Wheel G v x) (_hc : Good G v c) (ch : Chart (c ∘ x) p f)
    {n : Nat} (jam : ∀ i, i < n →
      BitFiber.Jam (cut G v).edge (pos x (turn i)) (run5 G v x f c i) (run5 G v x f c i)) :
    Chart (run5 G v x f c n ∘ x) (turn n) (paletteAt f n) := by
  induction n with
  | zero => exact ch
  | succ n ih =>
    have h := ih (fun i hi => jam i (Nat.lt_succ_of_lt hi))
    exact move_chart w h (jam_separates w h (jam n (Nat.lt_succ_self n)))

theorem Stuck5.chart (jam : Stuck5 G v x f c) (w : Wheel G v x)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (hn : n ≤ 5) :
    Chart (run5 G v x f c n ∘ x) (turn n) (paletteAt f n) :=
  run5_chart w hc ch (fun i hi => jam i (Nat.lt_of_lt_of_le hi hn))

noncomputable def readRole (f : Ink → Color) (a : Color) : Ink :=
  if h : ∃ i, f i = a then choose h else A

theorem readRole_spec {z : Shadow.Word} (ch : Chart z o f) (a : Color) :
    f (readRole f a) = a := by
  rw [readRole,dite_eq_left (named ch a)]
  exact choose_spec (named ch a)

noncomputable def runRole (G : Graph V) (v : V) (x : Seat → V) (f : Ink → Color)
    (c : V → Color) (n : Nat) (u : V) :=
  readRole (paletteAt f n) (run5 G v x f c n u)

noncomputable def back5 (G : Graph V) (v : V) (x : Seat → V) (f : Ink → Color)
    (c : V → Color) (l : List V) (u : V) : Color :=
  if u ∈ l then f (runRole G v x f c 5 u) else c u


theorem role5_spec (w : Wheel G v x) (hc : Good G v c) (ch : Chart (c ∘ x) p f)
    (jam : Stuck5 G v x f c) (n : Nat) (hn : n ≤ 5) (i : V) :
    paletteAt f n (runRole G v x f c n i) = run5 G v x f c n i :=
  readRole_spec (jam.chart w hc ch hn) _

theorem back5_valid (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c) :
    Good G v (back5 G v x f c l) ∧ BitFiber.Same (lanePin x l) c (back5 G v x f c l) := by
  have endRead := jam.chart w hc ch (Nat.le_refl 5)
  have value := role5_spec w hc ch jam 5 (Nat.le_refl 5)
  constructor
  · intro i j e eq
    obtain ⟨hi,hj⟩ := hs.2 i j e
    rw [back5,back5,ite_eq_left hi,ite_eq_left hj] at eq
    apply run5_good hc x f 5 _ _ e
    rw [← value i,← value j,ch.separate eq]
  · intro i pin
    rcases pin with off | ⟨a,rfl⟩
    · exact ite_eq_right off
    · have start := ch.read a
      have last := endRead.read a
      change run5 G v x f c 5 (x (Shadow.atSeat p a)) = _ at last
      simp only [Function.comp_apply,Shadow.at_p] at start last
      rw [back5,ite_eq_left (in_table w hs a),start]
      exact congrArg f (endRead.separate ((value (x a)).trans last))

theorem run5_off (w : Wheel G v x) (hs : Supports (cut G v) l) (off : u ∉ l)
    (c : V → Color) (f : Ink → Color) (n : Nat) : run5 G v x f c n u = c u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run5,move,Kempe.switchAt,Kempe.paint_out]
    · exact ih
    · exact fun hit => off (block_in_table w hs (o := turn n) (f := paletteAt f n) hit)

theorem run5_inj {d : V → Color} (eq : run5 G v x f c n = run5 G v x f d n) :
    c = d := by
  induction n with
  | zero => exact eq
  | succ n ih =>
    rw [run5,run5] at eq
    apply ih
    simpa only [move_twice] using congrArg (move G v x (turn n) (paletteAt f n)) eq

theorem back5_inj (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    {d : V → Color} (hd : Good G v d) (chd : Chart (d ∘ x) p f) (jamd : Stuck5 G v x f d)
    (eq : back5 G v x f c l = back5 G v x f d l) : c = d := by
  apply run5_inj (G := G) (v := v) (x := x) (f := f) (n := 5)
  funext i
  have h := congrFun eq i
  by_cases hi : i ∈ l
  · rw [back5,back5,ite_eq_left hi,ite_eq_left hi] at h
    rw [← role5_spec w hc ch jam 5 (Nat.le_refl 5) i,
      ← role5_spec w hd chd jamd 5 (Nat.le_refl 5) i,ch.separate h]
  · rw [back5,back5,ite_eq_right hi,ite_eq_right hi] at h
    rw [run5_off w hs hi,run5_off w hs hi,h]


abbrev runHit (G : Graph V) (v : V) (x : Seat → V) (f : Ink → Color)
    (c : V → Color) (n : Nat) := Block G v x (turn n) (paletteAt f n) (run5 G v x f c n)

theorem role5_step (w : Wheel G v x) (hc : Good G v c) (ch : Chart (c ∘ x) p f)
    (jam : Stuck5 G v x f c) (u : V) (n : Nat) (hn : n < 5) :
    Roles.Step (runRole G v x f c n u) (runRole G v x f c (n+1) u) (runHit G v x f c n u) := by
  have old := jam.chart w hc ch (Nat.le_of_lt hn)
  have value := role5_spec w hc ch jam n (Nat.le_of_lt hn) u
  have last := role5_spec w hc ch jam (n+1) hn u
  change paletteAt f n (tau _) = Kempe.paint (run5 G v x f c n) (paletteAt f n A)
    (paletteAt f n C) (runHit G v x f c n) u at last
  unfold Roles.Step
  split
  next hit =>
    rw [Kempe.paint_in hit] at last
    rcases hit.ends with a|g
    · rw [a,Kempe.flip_left] at last
      exact .inl ⟨old.separate (value.trans a),Shadow.tau_inj (y := A) (old.separate last)⟩
    · rw [g,Kempe.flip_right] at last
      exact .inr ⟨old.separate (value.trans g),Shadow.tau_inj (y := D) (old.separate last)⟩
  next miss =>
    rw [Kempe.paint_out miss,← value] at last
    exact Shadow.tau_inj ((old.separate last).trans (Shadow.tau_rev _).symm)

/-- 对齐后若某顶点回到实色，则从这个顶点看见的角色轨迹也闭合。 -/
theorem role5_closed (w : Wheel G v x) (_hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    (mem : u ∈ l) (eq : back5 G v x f c l u = c u) :
    runRole G v x f c 5 u = runRole G v x f c 0 u := by
  rw [back5,ite_eq_left mem] at eq
  exact ch.separate (eq.trans (role5_spec w hc ch jam 0 (by decide) u).symm)

theorem back5_hit_c (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    (hit : runHit G v x f c 0 u) (old : c u = f C) : back5 G v x f c l u ≠ c u := by
  intro eq
  have go := role5_step w hc ch jam u
  have last := go 4 (by decide)
  rw [role5_closed w hs hc ch jam (block_in_table w hs hit) eq] at last
  have a := Roles.never_c (go 0 (by decide)) (go 1 (by decide)) (go 2 (by decide))
    (go 3 (by decide)) last hit
  have k : f (runRole G v x f c 0 u) = f C := (role5_spec w hc ch jam 0 (by decide) u).trans old
  exact nomatch a.symm.trans (ch.separate k)

/-- 旧 B 不会被第一步碰到，与 s 相邻时第二步必以 C 角色被触及。
    将同一条角色轨迹的起读点移一位即可应用五步禁返引理。 -/
theorem back5_old_b (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    {u : V} (edge : (cut G v).edge (x s) u) (old : c u = f B) :
    back5 G v x f c l u ≠ c u := by
  intro eq
  have miss : ¬ runHit G v x f c 0 u := by
    intro h
    have a : c u = f A ∨ c u = f C := h.ends
    rcases a with h|h <;> exact nomatch ch.separate (old.symm.trans h)
  have still : run5 G v x f c 1 u = f B := (Kempe.paint_out miss).trans old
  have start : run5 G v x f c 1 (x s) = f C := (jam.chart w hc ch (n := 1) (by decide)).read p
  have hit : runHit G v x f c 1 u :=
    (Kempe.Walk.start (.inl start)).step (.inl edge) (.inr still)
  have go := role5_step w hc ch jam u
  have last := go 4 (by decide)
  rw [role5_closed w hs hc ch jam (hs.2 _ _ edge).2 eq] at last
  have a := Roles.never_c (go 1 (by decide)) (go 2 (by decide)) (go 3 (by decide))
    last (go 0 (by decide)) hit
  have k : paletteAt f 1 (runRole G v x f c 1 u) = paletteAt f 1 C :=
    (role5_spec w hc ch jam 1 (by decide) u).trans still
  exact nomatch a.symm.trans ((jam.chart w hc ch (n := 1) (by decide)).separate k)


/-- 保留 q 到 s 的任意旧 BC 走法时，即便只用其子图的边，也能找到一个
    第一步被触及、第五步统一还原色名后仍然不同的旧 C。 -/
theorem back5_every_c (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    {F : V → V → Prop} (sub : ∀ i j, F i j → (cut G v).edge i j)
    (route : Link F c (f B) (f C) (x q) (x s)) :
    ∃ u, c u = f C ∧ back5 G v x f c l u ≠ c u ∧ Link F c (f B) (f C) (x s) u ∧
      runHit G v x f c 0 u := by
  apply byContradiction
  intro no
  have miss (i : V) (seen : Link F c (f B) (f C) (x s) i) : ¬ runHit G v x f c 0 i := by
    intro hit
    have was : c i = f A ∨ c i = f C := hit.ends
    have old : c i = f C := by
      rcases seen.ends with b|g
      · rcases was with a|a <;> exact nomatch ch.separate (b.symm.trans a)
      · exact g
    exact no ⟨i,old,back5_hit_c w hs hc ch jam hit old,seen,hit⟩
  have cross (i : V) (seen : Link F c (f B) (f C) (x s) i) :
      Link (cut G v).edge (run5 G v x f c 1) (f C) (f B) (x s) i := by
    have step (j : V) (h : Link F c (f B) (f C) (x s) j) :
        Two (run5 G v x f c 1) (f C) (f B) j := by
      have still : run5 G v x f c 1 j = c j := Kempe.paint_out (miss j h)
      unfold Two
      rw [still]
      exact h.ends.symm
    generalize ex : x s = start at seen ⊢
    induction seen with
    | start h =>
      subst start
      exact .start (step _ (.start h))
    | step prev e h ih =>
      subst start
      exact ih.step (e.imp (sub _ _) (sub _ _)) (step _ (prev.step e h))
  exact jam_separates w (jam.chart w hc ch (n := 1) (by decide)) (jam 1 (by decide))
    (cross _ (Reduction.reverse_walk route))

theorem back5_old_c (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c) :
    ∃ u, c u = f C ∧ back5 G v x f c l u ≠ c u ∧ Link (cut G v).edge c (f B) (f C) (x s) u := by
  have path : Link (cut G v).edge c (c (x q)) (c (x s)) (x q) (x s) := (jam 0 (by decide)).1
  rw [show c (x q) = f B from ch.read q,show c (x s) = f C from ch.read s] at path
  obtain ⟨u,old,diff,seen,_⟩ := back5_every_c w hs hc ch jam (fun _ _ e => e) path
  exact ⟨u,old,diff,seen⟩


/-- 换一对色时，所有第三色的支撑逐点保持，双向成立。 -/
theorem step_untouched (G : Graph V) (v : V) (x : Seat → V) (f : Ink → Color)
    (c : V → Color) (u : V) (n : Nat) {a : Color}
    (left : a ≠ paletteAt f n A) (right : a ≠ paletteAt f n C) :
    run5 G v x f c (n+1) u = a ↔ run5 G v x f c n u = a := by
  rw [run5,move,Kempe.switchAt]
  by_cases h : runHit G v x f c n u
  · rw [Kempe.paint_in h,Kempe.flip_eq_iff]
    simp [Kempe.flip,left,right]
  · rw [Kempe.paint_out h]

/-- 第三步从 q 交换实色 B、D，q 的旧 D 邻点全部换为 B。
    前两步没有动过 D，后两步不会动 B。最后的 B 对齐回 C。 -/
theorem back5_q_d_iff (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    {u : V} (edge : (cut G v).edge (x q) u) :
    back5 G v x f c l u = f C ↔ c u = f D := by
  have da : f D ≠ f A := fun h => nomatch ch.separate h
  have db : f D ≠ f B := fun h => nomatch ch.separate h
  have dc : f D ≠ f C := fun h => nomatch ch.separate h
  have ba : f B ≠ f A := fun h => nomatch ch.separate h
  have bc : f B ≠ f C := fun h => nomatch ch.separate h
  have early : run5 G v x f c 2 u = f D ↔ c u = f D :=
    (step_untouched G v x f c u 1 dc db).trans (step_untouched G v x f c u 0 da dc)
  have late : run5 G v x f c 5 u = f B ↔ run5 G v x f c 3 u = f B :=
    (step_untouched G v x f c u 4 ba bc).trans (step_untouched G v x f c u 3 db.symm ba)
  have root : run5 G v x f c 2 (x q) = f B := (jam.chart w hc ch (n := 2) (by decide)).read p
  have middle : run5 G v x f c 3 u = f B ↔ run5 G v x f c 2 u = f D := by
    change Kempe.paint (run5 G v x f c 2) (f B) (f D) (runHit G v x f c 2) u = f B ↔ _
    by_cases h : runHit G v x f c 2 u
    · rw [Kempe.paint_in h,Kempe.flip_eq_iff,Kempe.flip_left]
    · rw [Kempe.paint_out h]
      exact iff_of_false (fun eq => run5_good hc x f 2 _ _ edge (root.trans eq.symm))
        (fun eq => h ((Kempe.Walk.start (.inl root)).step (.inl edge) (.inr eq)))
  have endRead := jam.chart w hc ch (n := 5) (Nat.le_refl _)
  have endValue := role5_spec w hc ch jam 5 (Nat.le_refl 5) u
  rw [back5,ite_eq_left (hs.2 _ _ edge).2,← early,← middle,← late,← endValue]
  change f _ = f C ↔ paletteAt f 5 _ = paletteAt f 5 C
  exact ⟨fun h => congrArg _ (ch.separate h),fun h => congrArg _ (endRead.separate h)⟩

theorem back5_q_c (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    {u : V} (edge : (cut G v).edge (x q) u) (old : c u = f C) :
    back5 G v x f c l u ≠ c u := by
  intro eq
  have d := (back5_q_d_iff w hs hc ch jam edge).mp (eq.trans old)
  exact nomatch ch.separate (old.symm.trans d)


/-- 若同一点同时邻接 q、s，初态只能取 A。
    初态取 D 会在对齐后变 C，从而撞上 s。 -/
theorem back5_qs_a (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    {u : V} (qEdge : (cut G v).edge (x q) u) (sEdge : (cut G v).edge (x s) u) :
    c u = f A := by
  have b : c (x q) = f B := ch.read q
  have g : c (x s) = f C := ch.read s
  obtain ⟨j,e⟩ := named ch (c u)
  cases j with
  | A => exact e.symm
  | B => exact False.elim (hc _ _ qEdge (b.trans e))
  | C => exact False.elim (hc _ _ sEdge (g.trans e))
  | D =>
    obtain ⟨proper,fixed⟩ := back5_valid w hs hc ch jam
    have last := (back5_q_d_iff w hs hc ch jam qEdge).mpr e.symm
    exact False.elim (proper _ _ sEdge ((fixed _ (.inr ⟨s,rfl⟩)).trans (g.trans last.symm)))

end Xinghan.Fixed
