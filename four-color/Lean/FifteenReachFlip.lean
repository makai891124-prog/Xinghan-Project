import FifteenReachMask

/-!
每一端都有保持因子多重集的不动点自由对合。有一个左端操作只在合法记录上需要无不动点。右端甚至无须此前提。
-/
namespace Xinghan.Marked.Contact.Span.Reach
open Q
variable {n : Nat}

open EndFilm

theorem cancel (x y : Q) : x+y+y=x := by rw [assocQ,doubleQ,add0]

theorem swap (x a : Q) : (pair (x+a) a).Perm (pair x a) := by
  unfold pair;rw [cancel]
  exact List.Perm.swap _ _ _

def stepL : EndFilm → Q → Q → Q × Q
  | D,x,y => (x,y+exp .a)
  | C,x,y => (x,y+(1+x))
  | S,x,y => (x+exp .a,y+1)

def stepR (u v z r : Q) := (z+exp .a,r+shade u v)

theorem stepL_twice (k x y) :
    stepL k (stepL k x y).1 (stepL k x y).2=(x,y) := by
  cases k <;> simp [stepL,cancel]

theorem stepR_twice (u v z r) :
    stepR u v (stepR u v z r).1 (stepR u v z r).2=(z,r) := by
  simp [stepR,cancel]

theorem nontrivial (x h : Q) (p : h≠0) : x+h≠x := by
  intro u
  apply p
  have a := congrArg (fun r => x+r) u
  simpa [←assocQ] using a

theorem movesL (k x y) (ok : 0∉lf k x y) : stepL k x y≠(x,y) := by
  intro h
  cases k with
  | D => exact nontrivial y _ (exp_nz .a) (congrArg Prod.snd h)
  | S => exact nontrivial x _ (exp_nz .a) (congrArg Prod.fst h)
  | C =>
    have a : (1:Q)+x≠0 := by
      intro u
      exact ok (by simp [lf,u])
    exact nontrivial y _ a (congrArg Prod.snd h)

theorem movesR (u v z r) : stepR u v z r≠(z,r) :=
  fun h => nontrivial z _ (exp_nz .a) (congrArg Prod.fst h)

theorem permL (k x y) : (lf k (stepL k x y).1 (stepL k x y).2).Perm (lf k x y) := by
  cases k with
  | D => exact (swap y (exp .a)).append_right _
  | C => exact (swap y (1+x)).append_right _
  | S =>
    simp only [lf,stepL]
    have p : (1:Q)+(x+exp .a)+(y+1)=1+x+y+exp .b := by
      rw [← assocQ (1:Q) x,swapAdd (1+x) (exp .a) y 1]
      rfl
    rw [p]
    exact ((swap _ _).append (swap _ _) |>.append (swap _ _)).append_right _

theorem permR (u v z r) :
    (rf u v (stepR u v z r).1 (stepR u v z r).2).Perm (rf u v z r) := by
  simp only [rf,stepR]
  rw [← assocQ (exp .a) z,swapAdd (exp .a+z) (exp .a)]
  exact ((swap _ _).append (swap _ _) |>.append (swap _ _)).append_right _


theorem localL (k x y) (e : NearEdge) :
    atLeft k (stepL k x y).1 (stepL k x y).2 ⟨e.val,by omega⟩ =
    atLeft k x y ⟨e.val,by omega⟩ := by
  obtain ⟨a,b⟩ := nearLeft k e
  cases k with
  | D | C => simp [atLeft,read_left,stepL,col,a]
  | S => simp [atLeft,read_left,stepL,col,a,b rfl]

theorem localR (u v z r) (e : NearEdge) :
    atRight u v (stepR u v z r).1 (stepR u v z r).2 ⟨e.val,by omega⟩ =
    atRight u v z r ⟨e.val,by omega⟩ := by
  obtain ⟨a,b⟩ := nearRight e
  simp [atRight,read_right,col,a,b]

theorem screenL (k x y) (l : List NearEdge) :
    (lf k (stepL k x y).1 (stepL k x y).2).Perm (lf k x y) ∧
    l.map (fun e => atLeft k (stepL k x y).1 (stepL k x y).2 ⟨e.val,by omega⟩) =
    l.map (fun e => atLeft k x y ⟨e.val,by omega⟩) := by
  exact ⟨permL _ _ _,List.map_congr_left (fun e _ => localL _ _ _ e)⟩

theorem screenR (u v z r) (l : List NearEdge) :
    (rf u v (stepR u v z r).1 (stepR u v z r).2).Perm (rf u v z r) ∧
    l.map (fun e => atRight u v (stepR u v z r).1 (stepR u v z r).2 ⟨e.val,by omega⟩) =
    l.map (fun e => atRight u v z r ⟨e.val,by omega⟩) := by
  exact ⟨permR _ _ _ _,List.map_congr_left (fun e _ => localR _ _ _ _ e)⟩

end Xinghan.Marked.Contact.Span.Reach
