import FifteenNeedleRings
import FifteenCompassForest

/-!
删去每个三端口碰到的唯一中心边，其余两边相邻。这里只使用名字和邻接。顶点表可以含平行边，边名必须分开。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}

/-- One of the three slots is marked as a center. The other two names differ. -/
def center (M : List E) (x y z : E) :=
  x ∉ M ∧ y ∉ M ∧ x≠y ∧ z ∈ M

def coversOne (M : List E) (t : Star E) :=
  center M t.1 t.2.1 t.2.2 ∨ center M t.2.1 t.2.2 t.1 ∨ center M t.2.2 t.1 t.2.1

def round (fs : List (Star E)) (x y z : E) :=
  (x,y,z) ∈ fs ∨ (z,x,y) ∈ fs ∨ (y,z,x) ∈ fs

def Next (fs : List (Star E)) (M : List E) (x y : E) :=
  ∃ z, center M x y z ∧ (round fs x y z ∨ round fs y x z)

theorem way (fs : List (Star E)) (M : List E) : BothWays (Next fs M) := by
  rintro x y ⟨z,⟨a,b,h,d⟩,k⟩
  exact ⟨z,⟨b,a,Ne.symm h,d⟩,k.symm⟩

theorem turn {u v w : P} (h : distinct u v w) : distinct v w u :=
  ⟨h.2.1,h.2.2,h.1⟩

theorem at_round (h : Proper fs b) (a : round fs x y z) : distinct (b x) (b y) (b z) := by
  have t (i j k : E) (e : (i,j,k)∈fs) : distinct (b i) (b j) (b k) :=
    (sum_zero_iff ..).mp (h _ e)
  rcases a with a|a|a
  · exact t _ _ _ a
  · exact turn (t _ _ _ a)
  exact turn (turn (t _ _ _ a))

theorem at_next (h : Proper fs b) (a : Next fs M x y) :
    ∃ z ∈ M, distinct (b x) (b y) (b z) ∧ (round fs x y z ∨ round fs y x z) := by
  obtain ⟨z,u,v⟩ := a
  refine ⟨z,u.2.2.2,?_,v⟩
  rcases v with f|f
  · exact at_round h f
  obtain ⟨i,j,k⟩ := at_round h f
  exact ⟨Ne.symm i,Ne.symm k,Ne.symm j⟩

theorem next_off (a : Next fs M x y) : x ∉ M ∧ y ∉ M ∧ x≠y := by
  obtain ⟨_,⟨u,v,t,_⟩,_⟩ := a
  exact ⟨u,v,t⟩

variable [DecidableEq E]

def Matching (fs : List (Star E)) (M : List E) :=
  (∀ x ∈ M, x ∈ names fs) ∧ ∀ v ∈ fs, coversOne M v

def Active (fs : List (Star E)) (M : List E) (x : E) := x ∈ names fs ∧ x ∉ M

theorem incident (h : x ∈ names fs) : ∃ y z, round fs x y z := by
  have a := (mem_dedup (edges fs) x).mp h
  clear h
  induction fs with
  | nil => simp [edges] at a
  | cons t fs ih =>
    obtain ⟨i,j,k⟩ := t
    simp only [edges,List.mem_cons] at a
    rcases a with rfl|rfl|rfl|e
    · exact ⟨j,k,.inl List.mem_cons_self⟩
    · exact ⟨k,i,.inr (.inl List.mem_cons_self)⟩
    · exact ⟨i,j,.inr (.inr List.mem_cons_self)⟩
    obtain ⟨b,c,d⟩ := ih e
    refine ⟨b,c,?_⟩
    rcases d with f|f|f
    · exact .inl (List.mem_cons_of_mem _ f)
    · exact .inr (.inl (List.mem_cons_of_mem _ f))
    exact .inr (.inr (List.mem_cons_of_mem _ f))


theorem slot (m : Matching fs M) (t : round fs x y z) :
    center M x y z ∨ center M y z x ∨ center M z x y := by
  rcases t with e|e|e
  · exact m.2 _ e
  · rcases m.2 _ e with u|u|u
    · exact .inr (.inr u)
    · exact .inl u
    exact .inr (.inl u)
  rcases m.2 _ e with u|u|u
  · exact .inr (.inl u)
  · exact .inr (.inr u)
  exact .inl u

omit [DecidableEq E] in
theorem rotate (t : round fs x y z) : round fs y z x := by
  rcases t with e|e|e
  · exact .inr (.inl e)
  · exact .inr (.inr e)
  exact .inl e

theorem neighbor (m : Matching fs M) (a : Active fs M x) : ∃ y, Next fs M x y := by
  obtain ⟨y,z,t⟩ := incident a.1
  rcases slot m t with u|u|u
  · exact ⟨y,z,u,.inl t⟩
  · exact False.elim (a.2 u.2.2.2)
  exact ⟨z,way fs M _ _ ⟨y,u,.inl (rotate (rotate t))⟩⟩

def turnBit (x y : E) := decide (x≠y)

theorem alt : Exchange.Alt (turnBit (E:=E)) := by
  exact ⟨fun _ => by simp [turnBit],fun i j => by simp [turnBit,ne_comm]⟩

def Even (fs : List (Star E)) (M : List E) := Stable (Next fs M) turnBit

def Group (fs : List (Star E)) (M : List E) (x y : E) :=
  Reach (Next fs M) turnBit x y

theorem here (fs : List (Star E)) (M : List E) (x : E) : Group fs M x x :=
  ⟨false,.stay _⟩

theorem back (a : Group fs M x y) : Group fs M y x := by
  obtain ⟨i,p⟩ := a
  exact ⟨i,p.back (way fs M) alt⟩

theorem meet (a : Group fs M x y) (k : Group fs M y z) : Group fs M x z := by
  obtain ⟨i,p⟩ := a
  obtain ⟨j,q⟩ := k
  exact ⟨_,p.thenGo q⟩

theorem link (t : Next fs M x y) : Group fs M x y := ⟨_,across t turnBit⟩

theorem empty_slot (a : Group fs M x y) (b : x ∉ M) : y ∉ M := by
  obtain ⟨_,p⟩ := a
  induction p with
  | stay => exact b
  | next _ h _ => exact (next_off h).2.1

end Xinghan.Marked.Ribbon
