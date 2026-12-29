import FifteenFareBill

/-!
在剩余树上只看一个组。两问组保留至少十四个真实输入，三问组已经花费至少六点。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}

def shard (r : P) (l : List Probe) : Event :=
  fun x => decide (x.total=r) && unlit (tests l) x

def Stratum (r : P) (g : Event) := ∀ x,g x=true → x.total=r

theorem layer (r : P) (l : List Probe) : Stratum r (shard r l) := by
  intro x h
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem population (r : P) (l : List Probe) : cards (shard r l)=count r l := by
  have f (u : P) : four u (fun x => yes (shard r l x))=
      if u=r then left u (tests l) else 0 := by
    have o : four u (fun _ => 0)=0 := rfl
    split
    next h =>
      apply Int.le_antisymm <;> apply four_step <;> intro x t <;> simp [shard,t,h]
    next h =>
      rw [← o]
      apply Int.le_antisymm <;> apply four_step <;> intro x t <;> simp [shard,t,h,yes]
  unfold cards all tri count
  simp only [f]
  cases r <;> simp

theorem onward (h : exact (dark l) s) (r : P) : exact (shard r (pick r l)) s := by
  have k (x : State) (e : shard r (pick r l) x=true) : dark l x=true := by
    rw [run,layer _ _ x e]; exact (Bool.and_eq_true_iff.mp e).2
  exact fun x y a b => h x y (k _ a) (k _ b)

theorem two_eq (a : (shape p).total=r) (b : (shape q).total=r)
    (t : x.total=r) :
    shard r [p,q] x=true ↔ lamp (shape p) x=false ∧ lamp (shape q) x=false := by
  simp [shard,unlit,tests,lamp,a,b,t]

theorem close_pair (a : (shape p).total=r) (b : (shape q).total=r)
    (t : x.total=r) :
    shard r [p,q] x=true ↔ measure (shape p) x=false ∧ measure (shape q) x=false := by
  rw [two_eq a b t]
  simp [lamp,a,b,t]

theorem length_cases (k : Check r l) (a : inside r l) :
    (∃ p q, l=[p,q] ∧ (shape p).total=r ∧ (shape q).total=r ∧
      Adj (shape p) (shape q) ∧ 14≤cards (shard r l)) ∨
    (l.length=3 ∧ 6≤paid l) := by
  match l with
  | [p,q] =>
    have f : 14≤count r [p,q] ∧ count r [p,q]≤16 := by simpa [Check] using k
    rw [population]
    exact Or.inl ⟨p,q,rfl,a p (by simp),a q (by simp),pair_near f.2,f.1⟩
  | [p,q,v] =>
    have f : 0≤count r [p,q,v] ∧ count r [p,q,v]≤2 := by simpa [Check] using k
    exact Or.inr ⟨rfl,flank a f.2⟩
  | [] | [_] | _::_::_::_::_ => simp [Check] at k

end Xinghan.Marked.Listen.Hear.Fee
