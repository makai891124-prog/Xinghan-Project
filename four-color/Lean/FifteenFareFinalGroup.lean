import FifteenFareRoles

/-!
三组共用一棵树。前两组各至少六点，剩下的一组前后合并至少十二点。十二问限制下二十四点同时最优。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}
variable {m : Nat}
variable {d : Axes}


theorem swap_adj (h : Adj a b) : Adj b a := by
  unfold Adj at h ⊢
  grind

theorem two_finish (h : (shape p).total=.b) (k : (shape q).total=.b)
    (a : Adj (shape p) (shape q)) (e : exact (shard .b [p,q]) s)
    (c : 14≤cards (shard .b [p,q])) (t : depth s≤4) : 12≤paid [p,q]+worst fee s := by
  have along := layer .b [p,q]
  have f : ∀ d,Case d (shard .b [p,q]) (d.read (shape p)) (d.read (shape q)) :=
    fun d => on_board d h k
  simp [paid]
  rcases two_cost h with i|i <;> rcases two_cost k with j|j
  · have w := both_cheap (single_edge i) (single_edge j) a f
    have u := pack_limit e along t c w
    omega
  · have u := pair_limit e along t c (one_cheap (single_edge i) a f)
    omega
  · have f' : ∀ d,Case d (shard .b [p,q]) (d.read (shape q)) (d.read (shape p)) :=
      fun d x b i j => f d x b j i
    have u := pair_limit e along t c (one_cheap (single_edge j) (swap_adj a) f')
    omega
  have u := price_two e along c
  omega

theorem three_accounts (a : inside r l) (k : Check r l)
    (e : exact (shard r l) s) (d : depth s≤4) :
    (l.length=2 ∧ 12≤paid l+worst fee s) ∨
    (l.length=3 ∧ 6≤paid l) := by
  rcases length_cases k a with ⟨p,q,rfl,h,w,t,c⟩|f
  · left
    refine ⟨rfl,?_⟩
    cases r with
    | z => exact zero_finish h w t e c
    | a => exact one_finish h w e c
    | b => exact two_finish h w t e c d
  exact .inr f

theorem residual (a : l.length≤8) (d : depth s≤4) (e : exact (dark l) s)
    (k : cards (dark l)≤16) : 24≤paid l+worst fee s := by
  obtain ⟨i,j,t⟩ := narrow a k
  have u := three_accounts (group .z l) i (onward e _) d
  have v := three_accounts (group .a l) j (onward e _) d
  have w := three_accounts (group .b l) t (onward e _) d
  have n := len_three l
  have p := paid_three l
  have y := sum_three l
  unfold Check at i j t
  omega

theorem lower_dots (h : Exact s) (a : depth s≤12) : 24≤worst fee s := by
  obtain ⟨l,u,c,d,f,e,k⟩ := eight h a
  exact Nat.le_trans (residual c d e k) f

theorem both_minimal : Exact realLow ∧ depth realLow=12 ∧ worst fee realLow=24 ∧
    (∀ s : Physical,Exact s → 12≤depth s ∧ (depth s≤12 → 24≤worst fee s)) :=
  ⟨issued_exact,real_depth,real_cost,fun _ h => ⟨lower h,lower_dots h⟩⟩

end Xinghan.Marked.Listen.Hear.Fee
