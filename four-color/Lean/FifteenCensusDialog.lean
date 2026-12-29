import FifteenCensusRich

/-!
轮次之间的反馈可以依赖此前全部匿名回答和总数，轮次内见亮就停。只要某段记录已能唯一确定答案，沿它实际问过的轮表就满足相应下界。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {X Y : Crowd} {p q : Nat → Bool}

abbrev Reply := Nat → Nat
abbrev Policy := Nat → List Reply → List Border

def answer (d : Nat) (X : Crowd) (l : List Border) : Reply :=
  fun n => left X (l.take n)%d

def trace (s : Policy) (d : Nat) (X : Crowd) : Nat → List (List Border)
  | 0 => []
  | k+1 =>
    let h := trace s d X k
    h ++ [s (left X []%d) (h.map (answer d X))]

theorem common_past {s : Policy} (h : Agree d (trace s d X k) X Y) :
    trace s d X k=trace s d Y k ∧
    (trace s d X k).map (answer d X)=(trace s d Y k).map (answer d Y) := by
  have a (r : List (List Border)) (w : Agree d r X Y) :
      r.map (answer d X)=r.map (answer d Y) := by
    apply List.map_congr_left
    intro l t
    exact funext (w.2 _ t)
  have g : trace s d X k=trace s d Y k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have u : Agree d (trace s d X k) X Y :=
        ⟨h.1,fun l r => h.2 l (List.mem_append_left _ r)⟩
      rw [trace,trace]
      dsimp only
      rw [a _ u,ih u,h.1]
  exact ⟨g,(a _ h).trans (congrArg (List.map (answer d Y)) g)⟩

def Done (s : Policy) (d k : Nat) (X : Crowd) :=
  ∀ Y : Crowd,left X []%d=left Y []%d →
    (trace s d X k).map (answer d X)=(trace s d Y k).map (answer d Y) →
      ∀ i<31,X i%d=Y i%d

theorem fixed_path {s : Policy} (u : Done s d k X) : Pins d X (trace s d X k) :=
  fun Y a => u Y a.1 (common_past a).2

theorem path_time (s : Policy) (d k : Nat) (X : Crowd) : (trace s d X k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [trace,ih]

theorem adaptive_sharp (s : Policy) :
    (∀ X k,Rich X → Done s 0 k X → 8≤k) ∧
    (∀ d X k,1<d → Done s d k X → 8≤k) ∧
    ∀ d X k,0<d → d%2=0 → Done s d k X → 9≤k := by
  refine ⟨?_,?_,?_⟩
  · intro X k r a
    simpa only [path_time] using adaptive_exact r (fixed_path a)
  · intro d X k r a
    simpa only [path_time] using count_lower r (anywhere (by omega) (fixed_path a))
  intro d X k r b a
  have t := anywhere r (fixed_path a)
  have g : 9≤(trace s d X k).length := (even_nine r b).2.2 _ t
  rwa [path_time] at g

end Xinghan.Marked.Listen.Hear.Census
