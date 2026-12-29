import FifteenMirrorRecover

/-!
只问未来能否闭合，恰有十七种历史。用区间编码的双向恢复与短实现给出上下界，不对任何长度的输入网作构型搜索。
-/
namespace Xinghan.Marked.Mirror

open Q

variable {i j k x y t : P} {s r u v w : List P}

def rank : Mark → Nat
  | .unit => 0
  | .void => 1
  | .two i odd => 2 + 2 * dots i + odd.toNat
  | .one i j => 8 + 3 * dots i + dots j

def atP (n : Nat) := if n=0 then P.z else if n=1 then P.a else P.b

def decode (n : Nat) : Mark :=
  if n=0 then .unit else if n=1 then .void
  else if n<8 then .two (atP ((n-2)/2)) (decide ((n-2)%2=1))
  else .one (atP ((n-8)/3)) (atP ((n-8)%3))

theorem point_back (i : P) : atP (dots i)=i := by cases i <;> rfl
theorem dot_back {n : Nat} (h : n<3) : dots (atP n)=n := by
  unfold atP
  split
  · exact (show n=0 by assumption).symm
  split
  · exact (show n=1 by assumption).symm
  change 2=n
  omega

theorem rank_bound (d : Mark) : rank d<17 := by
  cases d with
  | unit | void => decide
  | two i p => have := dot_bound i; cases p <;> simp [rank] <;> omega
  | one i j => have := dot_bound i; have := dot_bound j; simp [rank]; omega

theorem decode_rank (d : Mark) : decode (rank d)=d := by
  cases d with
  | unit | void => rfl
  | two i p => cases i <;> cases p <;> rfl
  | one i j => cases i <;> cases j <;> rfl

theorem rank_decode {n : Nat} (h : n<17) : rank (decode n)=n := by
  unfold decode
  split
  · exact (show n=0 by assumption).symm
  split
  · exact (show n=1 by assumption).symm
  split
  · rw [rank,dot_back (by omega)]
    by_cases t : (n-2)%2=1 <;> simp only [t,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [rank,dot_back (by omega),dot_back (by omega)]
  omega

def index (s : List P) := rank (record s)
def cover {W : Type} (R : W → W → Prop) (k : Nat) (f : W → Nat) :=
  (∀ u, f u<k) ∧ (∀ u v, f u=f v → R u v)
def best {W : Type} (R : W → W → Prop) (k : Nat) (f : W → Nat) :=
  cover R k f ∧ (∀ n g, cover R n g → k≤n)

theorem optimal {W : Type} {R : W → W → Prop} {k : Nat} {f : W → Nat}
    (h : ∀ u, f u<k) (e : ∀ u v, R u v ↔ f u=f v)
    (g : Nat → W) (t : ∀ i<k, f (g i)=i) : best R k f := by
  refine ⟨⟨h,fun u v => (e u v).mpr⟩,?_⟩
  intro n F a
  apply Recall.cardinal (fun i => F (g i)) (fun i _ => a.1 _)
  intro i hi j hj he
  exact (t i hi).symm.trans (((e _ _).mp (a.2 _ _ he)).trans (t j hj))

theorem all_seventeen : best Same 17 index := by
  refine optimal (fun _ => rank_bound _) ?_ (fun n => sample (decode n)) ?_
  · intro u v
    rw [recorded]
    refine ⟨congrArg rank,fun h => ?_⟩
    simpa [index,decode_rank] using congrArg decode h
  intro n h
  rw [index,realized,rank_decode h]

end Xinghan.Marked.Mirror
