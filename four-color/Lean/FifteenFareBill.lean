import FifteenFareWire

/-!
每个收到三问且剩下至多两种的组，三道题合计至少要花六点。单点题没有只在一位轮换全部三值的三元组。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}

theorem three_values (f : i≠j) (g : i≠k) (h : j≠k) (u : P) :
    i=u ∨ j=u ∨ k=u := by
  revert f g h
  cases i <;> cases j <;> cases k <;> cases u <;> decide

theorem two_values (h : i=u ↔ j=u) (g : i=u ↔ k=u)
    (p : i≠j) (q : i≠k) (r : j≠k) : False := by
  have d := three_values p q r u
  have t : i=u := d.elim id (fun s => s.elim h.mpr g.mpr)
  exact p (t.trans (h.mp t).symm)

theorem not_three (ha : Tight a) (hb : Tight b) (hc : Tight c)
    (h : Adj a b) (k : Adj a c) (l : Adj b c) : False := by
  have i := adjacent_core ha hb h
  have j := adjacent_core ha hc k
  have u : a.first≠b.first → a.first≠c.first → b.first≠c.first → False :=
    two_values (ha.1.symm.trans (i.symm ▸ hb.1)) (ha.1.symm.trans (j.symm ▸ hc.1))
  have v : a.second≠b.second → a.second≠c.second → b.second≠c.second → False :=
    two_values (ha.2.1.symm.trans (i.symm ▸ hb.2.1)) (ha.2.1.symm.trans (j.symm ▸ hc.2.1))
  have w : a.third≠b.third → a.third≠c.third → b.third≠c.third → False :=
    two_values (ha.2.2.symm.trans (i.symm ▸ hb.2.2)) (ha.2.2.symm.trans (j.symm ▸ hc.2.2))
  unfold Adj at h k l
  grind

theorem charge (p : Probe) (u : (shape p).total=r) : fee p % 3 = dots (-r) := by
  rw [← u]; exact charge_fee p

theorem zero_cost (a : (shape p).total=.z) : fee p=0 ∨ 3≤fee p := by
  have h : fee p % 3=0 := charge p a
  omega

theorem one_cost (a : (shape p).total=.a) : 2≤fee p := by
  have h : fee p % 3=2 := charge p a
  omega

theorem two_cost (a : (shape p).total=.b) : fee p=1 ∨ 4≤fee p := by
  have h : fee p % 3=1 := charge p a
  omega

theorem flank (a : inside r [p,q,v]) (b : count r [p,q,v]≤2) : 6≤paid [p,q,v] := by
  obtain ⟨i,j,k⟩ := three_near b
  have l := a p (by simp)
  have m := a q (by simp)
  have n := a v (by simp)
  simp only [paid,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  cases r with
  | z =>
    have g : fee p=0 → fee q=0 → False := fun u t =>
      no_loop _ ((same_zero u).trans (same_zero t).symm ▸ i)
    have h : fee p=0 → fee v=0 → False := fun u t =>
      no_loop _ ((same_zero u).trans (same_zero t).symm ▸ j)
    have e : fee q=0 → fee v=0 → False := fun u t =>
      no_loop _ ((same_zero u).trans (same_zero t).symm ▸ k)
    rcases zero_cost l with l|l
    · have := (zero_cost m).resolve_left (g l)
      have := (zero_cost n).resolve_left (h l)
      omega
    rcases zero_cost m with m|m
    · have := (zero_cost n).resolve_left (e m)
      omega
    omega
  | a =>
    have := one_cost l; have := one_cost m; have := one_cost n
    omega
  | b =>
    have g : fee p=1 → fee q=1 → fee v=1 → False := fun d e f =>
      not_three (single_edge d) (single_edge e) (single_edge f) i j k
    rcases two_cost l with l|l <;> rcases two_cost m with m|m <;> rcases two_cost n with n|n
    · exact False.elim (g l m n)
    all_goals omega

end Xinghan.Marked.Listen.Hear.Fee
