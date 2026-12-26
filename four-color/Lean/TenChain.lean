import TenCycle

/-! 将两轮真实五步轨迹接到 D 时刻集上。三角面的有向抵消证书和局部边权
由外部给出，不借用全图不可补色的假设。 -/

namespace Xinghan.Ten

open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Boundary (Color)
open Xinghan.Reduction (Graph cut Supports)
open Xinghan.Fixed (Wheel Good Stuck5 runRole back5 turn)
open Classical

/-! 十个相对角色中，三个连续位置 D、B、C 与其余 A。 -/

def Clock (g : Time → Ink) : Prop :=
  ∀ i, (g (i+1) = B ↔ g i = D) ∧ (g (i+1) = C ↔ g i = B)

def stamp (g : Time → Ink) : Stamp := fun i => g i = D

theorem links {a b : Ink} {touch : Prop} (go : Roles.Step a b touch) :
    (b = B ↔ a = D) ∧ (b = C ↔ a = B) := by
  by_cases h : touch
  · rcases Roles.touched go h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  · have eq : b = Shadow.rev a := by simpa only [Roles.Step,ite_eq_right h] using go
    rw [eq]
    cases a <;> simp [Shadow.rev]

variable {g h : Time → Ink}

theorem Clock.marks (cg : Clock g) (i : Time) :
    (g (i+2) = C ↔ stamp g i) ∧ (g (i+2) = B ↔ stamp g (i+1)) := by
  have step := cg (i+1)
  rw [two_ticks] at step
  exact ⟨step.2.trans (cg i).1,step.1⟩

theorem Clock.sparse (cg : Clock g) : Sparse (stamp g) := by
  intro i hi
  have hb := (cg i).1.mpr hi
  have hc := (cg.marks i).1.mpr hi
  simp [stamp,hb,hc]

theorem Clock.notA (cg : Clock g) (i : Time) :
    recent (stamp g) i ↔ g (i+2) ≠ A := by
  obtain ⟨hc,hb⟩ := cg.marks i
  rw [recent,← hc,← hb]
  change _ ∨ _ ∨ g (i+2) = D ↔ _
  cases g (i+2) <;> simp

theorem Clock.pair (cg : Clock g) (ch : Clock h) (ne : ∀ i, g i ≠ h i) :
    Pair (stamp g) (stamp h) := by
  refine ⟨fun i a b => ne i (a.trans b.symm),?_⟩
  intro i
  rw [cg.notA,ch.notA]
  by_cases a : g (i+2) = A
  · exact .inr (fun b => ne _ (a.trans b.symm))
  · exact .inl a

theorem Clock.reconstruct (cg : Clock g) (ch : Clock h) (same : stamp g = stamp h) :
    g = h := by
  have agree (i : Time) : g (i+2) = h (i+2) := by
    have hc := (cg.marks i).1
    have hb := (cg.marks i).2
    have hd : g (i+2) = D ↔ stamp g (i+2) := Iff.rfl
    have ha := cg.notA i
    rw [same,← (ch.marks i).1] at hc
    rw [same,← (ch.marks i).2] at hb
    rw [same] at hd
    rw [same,ch.notA] at ha
    change g (i+2) = D ↔ h (i+2) = D at hd
    cases e : g (i+2) with
    | A => exact (byContradiction fun no => ha.mp no e).symm
    | B => exact (hb.mp e).symm
    | C => exact (hc.mp e).symm
    | D => exact (hd.mp e).symm
  funext i
  have eq : i+8+2 = i := by apply Fin.ext; simp [Fin.val_add]; omega
  exact eq ▸ agree (i+8)


/-! 有向边抵消的证书只列出各面及成对消去的内部边。 -/

abbrev Face (X : Type) := X × X × X
abbrev Edge (X : Type) := X × X

variable {X : Type} {E : X → X → Prop} {x : Seat → X} {ω : Stamp → Stamp → Int}

def sides (f : Face X) : List (Edge X) :=
  [(f.1,f.2.1),(f.2.1,f.2.2),(f.2.2,f.1)]

def border (x : Seat → X) : List (Edge X) :=
  [(x p,x q),(x q,x r),(x r,x s),(x s,x t),(x t,x p)]

def Disk (E : X → X → Prop) (x : Seat → X) :=
  ∃ faces : List (Face X), ∃ inside : List (Edge X),
    (∀ f ∈ faces, E f.1 f.2.1 ∧ E f.2.1 f.2.2 ∧ E f.2.2 f.1) ∧
    (faces.flatMap sides).Perm (border x ++ inside ++ inside.map Prod.swap)

theorem sum_opposite (w : Edge X → Int) (skew : ∀ a b, w (a,b) = -w (b,a))
    (inside : List (Edge X)) :
    ((inside.map Prod.swap).map w).sum = -(inside.map w).sum := by
  induction inside with
  | nil => simp
  | cons a rest ih =>
    rcases a with ⟨i,j⟩
    rw [List.map_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
    change w (j,i) + _ = _
    rw [skew j i]
    omega

theorem sum_faces (w : Edge X → Int) (faces : List (Face X))
    (flat : ∀ f ∈ faces, w (f.1,f.2.1) + w (f.2.1,f.2.2) + w (f.2.2,f.1) = 0) :
    ((faces.flatMap sides).map w).sum = 0 := by
  induction faces with
  | nil => rfl
  | cons f fs ih =>
    have front := flat _ List.mem_cons_self
    have tail := ih (fun j m => flat _ (List.mem_cons_of_mem _ m))
    rw [List.flatMap_cons,List.map_append,List.sum_append,tail]
    simp only [sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega

theorem perm_sum {L R : List Int} (p : L.Perm R) : L.sum = R.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih ik => exact ih.trans ik

theorem Disk.cancel (disk : Disk E x) (w : Edge X → Int)
    (skew : ∀ a b, w (a,b) = -w (b,a))
    (flat : ∀ a b c, E a b → E b c → E c a → w (a,b) + w (b,c) + w (c,a) = 0) :
    ((border x).map w).sum = 0 := by
  obtain ⟨faces,inside,edges,order⟩ := disk
  have sum := sum_faces w faces (fun f m =>
    flat _ _ _ (edges f m).1 (edges f m).2.1 (edges f m).2.2)
  rw [perm_sum (order.map w),List.map_append,List.sum_append,List.map_append,
      List.sum_append,sum_opposite w skew] at sum
  omega

theorem Lift.outer_ten (weight : Lift ω) (U : X → Stamp)
    (onRim : ∀ j, U (x j) = outer j) :
    ((border x).map (fun e => ω (U e.1) (U e.2))).sum = 10 := by
  simp only [border,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,onRim]
  have a : ω (outer p) (outer q) = 2 := weight.rim p
  have b : ω (outer q) (outer r) = 2 := weight.rim q
  have c : ω (outer r) (outer s) = 2 := weight.rim r
  have d : ω (outer s) (outer t) = 2 := weight.rim s
  have e : ω (outer t) (outer p) = 2 := weight.rim t
  rw [a,b,c,d,e]
  rfl

theorem Lift.impossible (weight : Lift ω) (disk : Disk E x) (U : X → Stamp)
    (onRim : ∀ j, U (x j) = outer j)
    (faces : ∀ a b c, E a b → E b c → E c a → Triangle (U a) (U b) (U c)) : False := by
  have zero := disk.cancel (fun e => ω (U e.1) (U e.2)) (fun _ _ => weight.skew _ _)
    (fun _ _ _ ab bc ca => weight.flat _ _ _ (faces _ _ _ ab bc ca))
  exact (show (10 : Int) ≠ 0 by decide) ((weight.outer_ten U onRim).symm.trans zero)


/-! 以两个连续通过五步检验的实际着色拼接出一个循环。 -/

def weave {Y : Type} (g h : Nat → Y) (i : Time) := if i.val < 5 then g i.val else h (i.val-5)

def Follows (a b : Ink) := (b = B ↔ a = D) ∧ (b = C ↔ a = B)

theorem weave_clock {g h : Nat → Ink}
    (first : ∀ n, n < 5 → Follows (g n) (g (n+1)))
    (second : ∀ n, n < 5 → Follows (h n) (h (n+1)))
    (half : g 5 = h 0)
    (back : (h 5 = B ↔ g 0 = B) ∧ (h 5 = C ↔ g 0 = C)) : Clock (weave g h) := by
  intro i
  change Follows _ _
  by_cases a : i.val < 4
  · have step : (i+1).val = i.val+1 := by simp [Fin.val_add]; omega
    rw [weave,weave,step,ite_eq_left (show i.val < 5 by omega),
      ite_eq_left (show i.val+1 < 5 by omega)]
    exact first _ (by omega)
  by_cases b : i.val = 4
  · have e : i = 4 := Fin.ext b
    subst i
    change Follows (g 4) (h 0)
    rw [← half]
    exact first 4 (by decide)
  by_cases c : i.val < 9
  · have step : (i+1).val = i.val+1 := by simp [Fin.val_add]; omega
    rw [weave,weave,step,ite_eq_right (show ¬ i.val < 5 by omega),
      ite_eq_right (show ¬ i.val+1 < 5 by omega),show i.val+1-5 = i.val-5+1 by omega]
    exact second _ (by omega)
  have e : i = 9 := by apply Fin.ext; omega
  subst i
  change Follows (h 4) (g 0)
  have z := second 4 (by decide)
  exact ⟨back.1.symm.trans z.1,back.2.symm.trans z.2⟩

variable {G : Graph X} {v u : X} {l : List X} {c d : X → Color} {f : Ink → Color}

noncomputable def tape (G : Graph X) (v : X) (x : Seat → X) (f : Ink → Color)
    (c d : X → Color) (u : X) : Time → Ink :=
  weave (fun n => runRole G v x f c n u) (fun n => runRole G v x f d n u)

theorem role_join (w : Wheel G v x)
    (hd : Good G v d) (chd : Chart (d ∘ x) p f) (jamd : Stuck5 G v x f d)
    (half : back5 G v x f c l = d) (m : u ∈ l) :
    runRole G v x f c 5 u = runRole G v x f d 0 u := by
  have eq := congrFun half u
  rw [back5,ite_eq_left m] at eq
  exact chd.separate (eq.trans (Fixed.role5_spec w hd chd jamd 0 (by decide) u).symm)

theorem role_close_bc (w : Wheel G v x)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    (back : ∀ i, (back5 G v x f d l i = f B ↔ c i = f B) ∧
      (back5 G v x f d l i = f C ↔ c i = f C)) (m : u ∈ l) :
    (runRole G v x f d 5 u = B ↔ runRole G v x f c 0 u = B) ∧
    (runRole G v x f d 5 u = C ↔ runRole G v x f c 0 u = C) := by
  have old : f (runRole G v x f c 0 u) = c u := Fixed.role5_spec w hc ch jam 0 (by decide) u
  have last : f (runRole G v x f d 5 u) = back5 G v x f d l u :=
    (ite_eq_left m).symm
  have same (j : Ink) (test : back5 G v x f d l u = f j ↔ c u = f j) :
      runRole G v x f d 5 u = j ↔ runRole G v x f c 0 u = j := by
    rw [← last,← old] at test
    exact ⟨fun h => ch.separate (test.mp (congrArg f h)),
      fun h => ch.separate (test.mpr (congrArg f h))⟩
  exact ⟨same _ (back u).1,same _ (back u).2⟩

theorem tape_clock (w : Wheel G v x)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    (hd : Good G v d) (chd : Chart (d ∘ x) p f) (jamd : Stuck5 G v x f d)
    (half : back5 G v x f c l = d)
    (back : ∀ i, (back5 G v x f d l i = f B ↔ c i = f B) ∧
      (back5 G v x f d l i = f C ↔ c i = f C)) (m : u ∈ l) :
    Clock (tape G v x f c d u) :=
  weave_clock (fun n hn => links (Fixed.role5_step w hc ch jam u n hn))
    (fun n hn => links (Fixed.role5_step w hd chd jamd u n hn))
    (role_join w hd chd jamd half m) (role_close_bc w hc ch jam back m)

theorem role_edge (w : Wheel G v x)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    {a b : X} (edge : (cut G v).edge a b) (n : Nat) (hn : n < 5) :
    runRole G v x f c n a ≠ runRole G v x f c n b := by
  intro h
  apply Fixed.run5_good hc x f n _ _ edge
  rw [← Fixed.role5_spec w hc ch jam n (Nat.le_of_lt hn) a,← Fixed.role5_spec w hc ch jam n (Nat.le_of_lt hn) b,h]

theorem tape_edge (w : Wheel G v x)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    (hd : Good G v d) (chd : Chart (d ∘ x) p f) (jamd : Stuck5 G v x f d)
    {a b : X} (edge : (cut G v).edge a b) (i : Time) :
    tape G v x f c d a i ≠ tape G v x f c d b i := by
  by_cases e : i.val < 5
  · exact (by simpa only [tape,weave,ite_eq_left e] using role_edge w hc ch jam edge i.val e)
  · exact (by simpa only [tape,weave,ite_eq_right e] using
      role_edge w hd chd jamd edge (i.val-5) (by omega))

theorem role_rim (w : Wheel G v x)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    (n : Nat) (hn : n < 5) (j : Seat) :
    runRole G v x f c n (x j) = Shadow.raw (Shadow.atSeat (Shadow.back (turn n)) j) := by
  have stage := jam.chart w hc ch (Nat.le_of_lt hn)
  have read := stage.read (Shadow.atSeat (Shadow.back (turn n)) j)
  rw [Shadow.redo] at read
  exact stage.separate ((Fixed.role5_spec w hc ch jam _ (Nat.le_of_lt hn) _).trans read)


/-- 只对五个固定座位编号。每次从 s 读起，起点沿边界前移三格。 -/
def number : Seat → Nat
  | p => 0
  | q => 1
  | r => 2
  | s => 3
  | t => 4

theorem number_inj {i j : Seat} (h : number i = number j) : i = j := by
  let seat : Nat → Seat := fun n =>
    match n with
    | 0 => p
    | 1 => q
    | 2 => r
    | 3 => s
    | _ => t
  have inv (i : Seat) : seat (number i) = i := by cases i <;> rfl
  exact (inv _).symm.trans ((congrArg seat h).trans (inv _))

theorem number_turn (n : Nat) : number (turn n) = (3*n) % 5 := by
  have jump (j : Seat) : number (Fixed.jump j) = (number j + 3) % 5 := by cases j <;> rfl
  induction n with
  | zero => rfl
  | succ n ih => rw [turn,jump,ih]; omega

theorem raw_D (o j : Seat) :
    Shadow.raw (Shadow.atSeat (Shadow.back o) j) = D ↔ j = Shadow.atSeat o t := by
  have eq (i : Seat) : Shadow.raw i = D ↔ i = t := by cases i <;> simp [Shadow.raw]
  rw [eq]
  constructor
  · intro h
    exact (Shadow.redo o j).symm.trans (congrArg (Shadow.atSeat o) h)
  · intro e
    rw [e,Shadow.undo]

theorem outer_index (j : Seat) (i : Time) :
    j = Shadow.atSeat (turn (i.val % 5)) t ↔ outer j i := by
  have last (o : Seat) : number (Shadow.atSeat o t) = (number o + 4) % 5 := by
    cases o <;> rfl
  rw [show ∀ a b : Seat, (a = b ↔ number a = number b) from
    fun _ _ => ⟨congrArg number,number_inj⟩,last,number_turn]
  cases j <;> simp only [number,outer,Fin.ext_iff] <;> omega

theorem tape_rim (w : Wheel G v x)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    (hd : Good G v d) (chd : Chart (d ∘ x) p f) (jamd : Stuck5 G v x f d)
    (j : Seat) : stamp (tape G v x f c d (x j)) = outer j := by
  funext i
  apply propext
  rw [← outer_index,← raw_D,stamp,tape,weave]
  by_cases h : i.val < 5
  · rw [ite_eq_left h,role_rim w hc ch jam i.val h j,Nat.mod_eq_of_lt h]
  · rw [ite_eq_right h,role_rim w hd chd jamd (i.val-5) (by omega) j,
      show i.val%5 = i.val-5 by omega]

theorem no_ten_bc (weight : Lift ω) (disk : Disk (cut G v).edge x)
    (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    (jamd : Stuck5 G v x f (back5 G v x f c l))
    (back : ∀ i, (back5 G v x f (back5 G v x f c l) l i = f B ↔ c i = f B) ∧
      (back5 G v x f (back5 G v x f c l) l i = f C ↔ c i = f C)) : False := by
  let d := back5 G v x f c l
  obtain ⟨hd,same⟩ := Fixed.back5_valid w hs hc ch jam
  have chd : Chart (d ∘ x) p f := by
    have eq : d ∘ x = c ∘ x := funext fun j => same _ (.inr ⟨j,rfl⟩)
    rwa [eq]
  let trace := tape G v x f c d
  have clock (a) (m : a ∈ l) : Clock (trace a) :=
    tape_clock w hc ch jam hd chd jamd rfl back m
  have pair (a b : X) (edge : (cut G v).edge a b) :
      Pair (stamp (trace a)) (stamp (trace b)) :=
    (clock a (hs.2 _ _ edge).1).pair (clock b (hs.2 _ _ edge).2)
      (tape_edge w hc ch jam hd chd jamd edge)
  refine weight.impossible disk (fun i => stamp (trace i))
    (tape_rim w hc ch jam hd chd jamd) ?_
  intro a b k ab bk ka
  exact ⟨(clock a (hs.2 _ _ ab).1).sparse,(clock b (hs.2 _ _ bk).1).sparse,
    (clock k (hs.2 _ _ ka).1).sparse,pair _ _ ab,pair _ _ bk,pair _ _ ka⟩

theorem no_ten (weight : Lift ω) (disk : Disk (cut G v).edge x)
    (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (jam : Stuck5 G v x f c)
    (jamd : Stuck5 G v x f (back5 G v x f c l))
    (back : back5 G v x f (back5 G v x f c l) l = c) : False :=
  no_ten_bc weight disk w hs hc ch jam jamd (fun _ => by rw [back]; exact ⟨Iff.rfl,Iff.rfl⟩)

end Xinghan.Ten
