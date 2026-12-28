import FifteenSpanAdaptive
import FifteenSpanBoundary

/-!
用实边写出任意长度的全体三岔口。保留核心二十三个点，每个中间段保留八个，尾段多留一个。直接核对相邻约束。
-/
namespace Xinghan.Marked.Contact.Span
open Q

open Edge
variable {n : Nat}

def onStar {A B : Type} (f : A → B) (s : Star A) : Star B :=
  (f s.1, f s.2.1, f s.2.2)

def base23 : List (Star Core) :=
  [(8,5,12),(12,9,15),(15,1,4),(0,2,6),(16,7,6),(5,7,10),(20,11,10),
   (9,11,13),(23,14,13),(1,14,3),(17,2,3),(16,18,21),(28,22,21),(20,22,24),
   (31,25,24),(23,25,26),(33,27,26),(17,27,19),(29,18,19),(32,28,30),
   (34,31,32),(35,33,34),(30,29,35)]

def inside (a b c : Q) (t : Slot → Q) : List (Star Q) :=
  [(b,t 2,t 5),(t 5,t 4,t 8),(t 8,t 7,t 10),(t 10,t 0,a),(t 3,c,t 1),
   (t 9,t 4,t 6),(t 11,t 7,t 9),(t 1,t 0,t 11),(t 6,t 2,t 3)]

def ring (i : Fin n) : List (Star (Edge n)) :=
  let x := entryAt i
  let t := next i
  [(x .a,t 2,t 5),(t 5,t 4,t 8),(t 8,t 7,t 10),(t 10,t 0,x .z),(t 3,x .b,t 1),
   (t 9,t 4,t 6),(t 11,t 7,t 9),(t 1,t 0,t 11)] ++
  if i.val+1 = n then [(t 6,t 2,t 3)] else []

def corePart (n : Nat) : List (Star (Edge n)) :=
  (base23 ++ (if n=0 then [(4,0,8)] else [])).map (onStar central)

def net (n : Nat) : List (Star (Edge n)) :=
   corePart n ++ (List.finRange n).flatMap ring

def sumPair (x y : Pair) : Pair := (x.1+y.1,x.2+y.2)
def balanced (s : Star Pair) : Prop := s.2.2 = sumPair s.1 s.2.1

theorem keep_rotations (n : Nat) (p : P) : tripleAt n p ∈ net n := by
  apply List.mem_append_left
  have contain (t : Star Core) (u : t ∈ base23) : onStar central t ∈ corePart n :=
    List.mem_map.mpr ⟨_,List.mem_append_left _ u,rfl⟩
  cases p
  · exact contain (8,5,12) (by decide)
  · exact contain (29,18,19) (by decide)
  exact contain (31,25,24) (by decide)

theorem core_balance {s} (h : s ∈ corePart n) (w : Word n) :
    balanced (onStar (cast w) s) := by
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
  change (core v.2.2) = sumPair (core v.1) (core v.2.1)
  have z : ∀ t ∈ base23, (core t.2.2) = sumPair (core t.1) (core t.2.1) := by decide
  rcases List.mem_append.mp m with m|m
  · exact z _ m
  split at m
  · obtain rfl := List.mem_singleton.mp m
    rfl
  contradiction

theorem inner_balance (w : Word n) (i : Fin n) {s} (h : s ∈ ring i) :
    balanced (onStar (cast w) s) := by
  have z : ∀ b : Bool, ∀ t ∈ inside 1 α₁ α₂ (output b), t.2.2=t.1+t.2.1 := by decide
  let C := fun x : Q => constant x
  have f : onStar (cast w) s ∈ (inside 1 α₁ α₂ (output (w i))).map (onStar C) := by
    have e : onStar (cast w) s ∈ (ring i).map (onStar (cast w)) := List.mem_map_of_mem h
    simp only [ring,List.map_append,List.map_cons,List.map_nil,onStar,entry_value] at e
    split at e
    · exact e
    simp only [List.map_nil,List.append_nil] at e
    exact List.mem_append_left [(C (output (w i) 6),C (output (w i) 2),C (output (w i) 3))] e
  obtain ⟨t,m,q⟩ := List.mem_map.mp f
  rw [← q]
  simp only [balanced,onStar,C,constant,sumPair,z _ t m]

theorem all_balance (w : Word n) {s} (h : s ∈ net n) : balanced (onStar (cast w) s) := by
  rcases List.mem_append.mp h with r|r
  · exact core_balance r w
  obtain ⟨i,_,g⟩ := List.mem_flatMap.mp r
  exact inner_balance w i g

theorem tr_bit (x y : Q) :
    decide (echo (x+y)=1) = (decide (echo x=1) ^^ decide (echo y=1)) := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> decide

theorem left_add (x y z : Pair) : j (sumPair x y) z = (j x z ^^ j y z) := by
  simp only [j,sumPair,spread,splash]
  rw [swapAdd,tr_bit]

theorem all_parity (w : Word n) : parity (table w) (net n) := by
  intro s m k
  have g := all_balance w m
  simp only [balanced,onStar] at g
  simp only [table,g,left_add]

theorem three_sufficient (w : Word n) (b : Bool) : Proper (net n) (painted w b) :=
  correct3 (all_parity w) b

theorem three_necessary (w : Word n) (a : Edge n)
    (k : Bool → Edge n → Bool) (f : Bool → Bool → P) :
    ¬ Proper (net n) (fun e => f (table w e a) (k (table w e a) e)) :=
  two_steps (keep_rotations n) w a k f

theorem table_paint (w : Word n) (b : Bool) (e : Edge n) :
    exp (painted w b e) = side b (cast w e) := by
  rw [painted,ink3,recover_three]
  apply read_phase
  cases b
  · exact (cast_live _ _).1
  exact (cast_live _ _).2

theorem changes_with_film (w : Word n) (b : Bool) (i : Fin n) :
    decide (painted w b (next i 4) = painted w b (central 4)) = w i := by
  simp only [painted,ink3,recover_three]
  simp only [cast]
  have q (d : Bool) :
      decide (phase (side b (constant (output d 4))) = phase (side b (core 4))) = d := by
    cases b <;> cases d <;> decide
  exact q (w i)

theorem unlabelled_recovery {w v : Word n} {b c : Bool} {f : P → P} (inj : Function.Injective f)
    (h : ∀ e, f (painted w b e) = painted v c e) : w=v := by
  funext i
  rw [← changes_with_film w b i,← changes_with_film v c i,← h,← h]
  simp [inj.eq_iff]

end Xinghan.Marked.Contact.Span
