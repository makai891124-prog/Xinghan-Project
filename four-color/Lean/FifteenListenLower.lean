import FifteenListenSix

/-!
从读数始终熄灭的一条历史出发。每个总量组都要覆盖三个相位，第一问必有盲点。按共同外线实际点数同时收取提问代价。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode

variable {E : Type} [DecidableEq E] {s : List E} {f : List (Star E)} {v : Star E}
variable {d c b : E → P}
variable {m n : Mode} {r j : P} {p : Star P} {ts : List (Star P)}
open DASFoundations

def bucket (p : Star P) := -(p.1+(p.2.1+p.2.2))

def due (r : P) := dots (-r)
def joint (r : P) := if r=.z then 3 else due r+due r

theorem belongs (a : line (live r j) p=.hi) : bucket p=r := by
  have u := ((line_live _ _ _).mp a).1
  unfold bucket
  rw [← cancelp]
  rw [← invp,u]; rfl

theorem price (p : Star P) :
    due (bucket p) ≤ Triple.cost p ∧
    (bucket p=.z → p.2.1+ -p.2.2≠.z → 3≤Triple.cost p) := by
  obtain ⟨x,y,w⟩ := p
  cases x <;> cases y <;> cases w <;> decide

def bill (ts : List (Star P)) := (ts.map Triple.cost).sum

def group (r : P) (ts : List (Star P)) := ts.filter (fun t => decide (bucket t=r))

def Paid (ts : List (Star P)) :=
  ∀ r j, ∃ t ∈ ts, line (live r j) t=.hi

theorem distinct_two {p q : Star P} (u : p ∈ ts) (w : q ∈ ts) (e : p ≠ q) :
    2≤ts.length ∧ Triple.cost p+Triple.cost q≤bill ts := by
  have one (x : Star P) (l : List (Star P)) (a : x ∈ l) :
      1≤l.length ∧ Triple.cost x≤bill l := by
    induction l with
    | nil => cases a
    | cons y l ih =>
      rw [List.length_cons]
      have b : bill (y::l) = Triple.cost y + bill l := by simp [bill]
      rw [b]
      rcases List.mem_cons.mp a with rfl|m
      · omega
      have t := ih m
      omega
  induction ts with
  | nil => cases u
  | cons x l ih =>
    have b : bill (x::l) = Triple.cost x + bill l := by simp [bill]
    rw [List.length_cons,b]
    rcases List.mem_cons.mp u with rfl|m <;> rcases List.mem_cons.mp w with rfl|n
    · exact (e rfl).elim
    · have k := one _ _ n; omega
    · have k := one _ _ m; omega
    have k := ih m n; omega

theorem group_bill (u : Paid ts) (r : P) :
    2 ≤ (group r ts).length ∧ joint r ≤ bill (group r ts) := by
  obtain ⟨x,hx,s⟩ := u r .z
  obtain ⟨y,hy,t⟩ := u r (-(x.2.1+ -x.2.2))
  have b := belongs s
  have c := belongs t
  have e : x≠y := by
    rintro rfl
    exact ((line_live _ _ _).mp t).2 (pn _)
  have m : x∈group r ts := by simp [group,hx,b]
  have n : y∈group r ts := by simp [group,hy,c]
  obtain ⟨i,j⟩ := distinct_two m n e
  refine ⟨i,?_⟩
  unfold joint
  split
  next eq =>
    have w := ((line_live _ _ _).mp s).2
    rw [zp] at w
    have a := (price x).2 (b.trans eq) w
    omega
  have a := (price x).1
  have z := (price y).1
  rw [b] at a
  rw [c] at z
  omega

end Xinghan.Marked.Listen
