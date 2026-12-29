import FifteenMirrorSize

/-!
片段沿同一接缝合并。合并满足结合律，可以取任意二分再拼回，也可以从左向右扫描。
-/
namespace Xinghan.Marked.Mirror

open Q

variable {i j k x y t : P} {s r u v w : List P}

def merge (d e : Mark) := record (sample d++sample e)

theorem act_merge (d e : Mark) (x : P) :
    act (merge d e) x=(act d x).bind (act e) := by
  rw [merge,record_eq,append,←record_eq,←record_eq,realized,realized]

theorem composed (s r : List P) : record (s++r)=merge (record s) (record r) := by
  apply unique
  funext x
  rw [act_merge,record_eq,record_eq,record_eq,append]

theorem identity (d : Mark) : merge .unit d=d ∧ merge d .unit=d := by
  simp only [merge,show sample .unit=[] from rfl,List.append_nil,List.nil_append,realized,and_self]

theorem assoc (d e f : Mark) : merge (merge d e) f=merge d (merge e f) := by
  have eq := congrArg record (List.append_assoc (sample d) (sample e) (sample f))
  simp only [composed,realized] at eq
  exact eq

theorem result (s : List P) : Returns s ↔ ∃ x, act (record s) x=some x := by
  rw [record_eq]
  rfl

def forward (d : Mark) (i : P) := merge d (.two i true)

theorem compiled (s : List P) (d : Mark) :
    s.foldl forward d=merge d (record s) := by
  induction s generalizing d with
  | nil => exact (identity d).2.symm
  | cons i s ih =>
    rw [List.foldl_cons,ih,forward,assoc]
    have f : record (i::s)=merge (.two i true) (record s) := composed [i] s
    rw [f]

theorem stream (s : List P) : s.foldl forward .unit=record s :=
  (compiled _ _).trans (identity _).1

def Bin (d : Mark) (x y : P) : Bool := decide (act d x=some y)

def collect (d : Mark) (e : Mark) : Prop := ∃ i j,
  act d i=some j ∧ act e j=some i

theorem reads (s r : List P) : Returns (s++r) ↔ collect (record s) (record r) := by
  simp only [Returns,chain,collect,record_eq]

theorem probe (d : Mark) (x y : P) :
    collect d (.one y x) ↔ Bin d x y=true := by
  simp only [Bin,decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,h,t⟩
    have z : run (gate y x) j=some i := (gate_action ..).trans t
    obtain ⟨rfl,rfl⟩ := gate_path.mp z
    exact h
  intro h
  exact ⟨x,y,h,by simp [act]⟩

end Xinghan.Marked.Mirror
