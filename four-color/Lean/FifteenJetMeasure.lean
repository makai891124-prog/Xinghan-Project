import FifteenJetLinear

/-!
同一份消元表直接计算一阶系数。左端与右端尚未合并，右端读数仍采用它自己的方向。
-/
namespace Xinghan.Marked.Contact.Span.Reach.Tangent
open Q
variable {n : Nat}

open EndFilm
abbrev RootL := Q × Q
abbrev RootR := Q × Q × Q × Q

def μL (k : EndFilm) : Measure RootL where
  read g := sum2 (wl k) fun x y => g (x,y)
  lin g h := plus2 _ (fun x y => g (x,y)) (fun x y => h (x,y))
  shift t := totalQ (lf k t.1 t.2)

def μR : Measure RootR where
  read g := sum4 wr fun u v z r => g (u,v,z,r)
  lin g h := plus4 _ (fun u v z r => g (u,v,z,r)) (fun u v z r => h (u,v,z,r))
  shift t := totalQ (rf t.1 t.2.1 t.2.2.1 t.2.2.2)

def xL (k : EndFilm) (i : Core) (t : RootL) := atLeft k t.1 t.2 i
def xR (j : TailEdge) (t : RootR) := atRight t.1 t.2.1 t.2.2.1 t.2.2.2 j

def colsL : List (RootL → Q) := [fun _ => 1,fun _ => b,Prod.fst,Prod.snd]
def colsR : List (RootR → Q) := [fun _ => 1,fun _ => b,Prod.fst,
  fun t => t.2.1,fun t => t.2.2.1,fun t => t.2.2.2]

theorem linear_left (k i) : SpanOf colsL (xL k i) := by
  have a : SpanOf colsL (fun _ => 1) := .seed _ (by simp [colsL])
  have e : SpanOf colsL (fun _ => b) := .seed _ (by simp [colsL])
  have h : SpanOf colsL Prod.fst := .seed _ (by simp [colsL])
  have f : SpanOf colsL Prod.snd := .seed _ (by simp [colsL])
  unfold xL atLeft
  simp only [read_left,zero_add]
  exact (((a.gated _ _).plus (e.gated _ _)).plus (h.gated _ _)).plus (f.gated _ _)

theorem linear_right (j) : SpanOf colsR (xR j) := by
  have a : SpanOf colsR (fun _ => 1) := .seed _ (by simp [colsR])
  have e : SpanOf colsR (fun _ => b) := .seed _ (by simp [colsR])
  have h : SpanOf colsR Prod.fst := .seed _ (by simp [colsR])
  have f : SpanOf colsR (fun t => t.2.1) := .seed _ (by simp [colsR])
  have g : SpanOf colsR (fun t => t.2.2.1) := .seed _ (by simp [colsR])
  have l : SpanOf colsR (fun t => t.2.2.2) := .seed _ (by simp [colsR])
  unfold xR atRight
  simp only [read_right,zero_add]
  exact (((((a.gated _ _).plus (e.gated _ _)).plus (h.gated _ _)).plus
    (f.gated _ _)).plus (g.gated _ _)).plus (l.gated _ _)

def lval (k i) := (μL k).single (xL k i)
def rval (j) := μR.single (xR j)

theorem const_left (k i) : (lval k i).1=L k i := singleL k i
theorem const_right (j) : (rval j).1=R j := singleR j

theorem noL (k) : (μL k).integrate (fun _ => (1,0))=(0,0) := by cases k <;> rfl
theorem noR : μR.integrate (fun _ => (1,0))=(0,0) := by rfl

theorem opening (k : EndFilm) :
    lval k 18=(match k with | D => (b,1) | C => (c,0) | S => (c,1)) ∧
    lval k 19=(match k with | D => (b,1) | C => (c,0) | S => (1,1)) := by
  cases k <;> exact ⟨rfl,rfl⟩

theorem closing : rval 22=(b,c) := by rfl

end Xinghan.Marked.Contact.Span.Reach.Tangent
