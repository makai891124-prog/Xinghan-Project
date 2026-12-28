import FifteenPulse

/-!
给每个圆盘一个非负整数价格。只在值为一的原点证书中取最低总价。
在同一张表上，若准备加入的线性因子有唯一最贵的一项，且最贵项尚有圆点，
支付这个圆点后仍是新问题的最低价证书。
-/

namespace Xinghan.Marked
open Q

variable {S : Type} {s : List S} {ls : List (List S)} {d : S → Nat}

def bill (w : S → Nat) (s : List S) (d : S → Nat) :=
  timesUsed s (fun i => w i * d i)

variable [DecidableEq S]

def MinBill (w : S → Nat) (s : List S) (ls : List (List S)) (d : S → Nat) :=
  LiveFilm s ls d ∧ ∀ t, LiveFilm s ls t → bill w s d ≤ bill w s t

theorem min_bill_exists (w : S → Nat) {d : S → Nat} (h : LiveFilm s ls d) :
    ∃ t, MinBill w s ls t := by
  by_cases e : ∀ t, LiveFilm s ls t → bill w s d ≤ bill w s t
  · exact ⟨d,h,e⟩
  simp only [Classical.not_forall,Nat.not_le] at e
  obtain ⟨_,u,_⟩ := e
  exact min_bill_exists w u
termination_by bill w s d

theorem bill_raise (w : S → Nat) (s : List S) (n : s.Nodup) {x : S} (m : x ∈ s) (d : S → Nat) :
    bill w s (raiseAt x d) = bill w s d + w x := by
  induction s with
  | nil => cases m
  | cons a s ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp n
    rcases List.mem_cons.mp m with rfl|k
    · have off (i : S) (y : i ∈ s) : w i * raiseAt x d i = w i * d i := by
        simp [raiseAt,show i ≠ x from fun f => p (f ▸ y)]
      rw [bill,bill,timesUsed,timesUsed,uses_match s off,show raiseAt x d x = d x + 1 by simp [raiseAt],
          Nat.mul_add,Nat.mul_one]
      omega
    have a0 : a ≠ x := fun t => p (t.symm ▸ k)
    have z := ih q k
    unfold bill at *
    rw [timesUsed,timesUsed,z,show raiseAt x d a = d a by simp [raiseAt,a0]]
    omega

theorem pulse_finds {a : List S} (hs : s.Nodup) (e : ∀ i ∈ a, i ∈ s)
    (h : pulse s ls d a ≠ 0) : ∃ i ∈ a, doubled s ls (raiseAt i d) ≠ 0 := by
  induction a with
  | nil => exact False.elim (h (pulse_zero ..))
  | cons i l ih =>
    rw [show i::l = [i]++l from rfl,pulse_add,pulse_dot hs _ _ (e i List.mem_cons_self)] at h
    by_cases f : doubled s ls (raiseAt i d) = 0
    · rw [f,zero_add] at h
      obtain ⟨j,m,v⟩ := ih (fun i b => e i (List.mem_cons_of_mem _ b)) h
      exact ⟨j,List.mem_cons_of_mem _ m,v⟩
    exact ⟨i,List.mem_cons_self,f⟩

theorem resupply {a : List S} (h : LiveFilm s (a::ls) d) :
    ∃ i ∈ a, LiveFilm s ls (raiseAt i d) := by
  obtain ⟨n,e,g,t⟩ := h
  have v : used s ls := fun l m => e l (List.mem_cons_of_mem _ m)
  obtain ⟨i,m,p⟩ := pulse_finds (ls:=ls) (d:=d) n (e a List.mem_cons_self)
    (by unfold pulse; rw [t]; exact one_nz)
  refine ⟨i,m,n,v,?_,(bit_ne (doubled_bit n v _)).mp p⟩
  rw [degreeZero,uses_raised _ n (e a List.mem_cons_self i m)]
  rw [degreeZero,List.length_cons] at g
  omega

theorem cheap_off {i j : S} {w : S → Nat} (h : MinBill w s ls (raiseAt i d))
    (u : i ∈ s) (v : j ∈ s) (less : w j < w i) : pulse s ls d [j] = 0 := by
  rw [pulse_dot h.1.1 _ _ v]
  obtain ⟨⟨n,e,g,_⟩,low⟩ := h
  apply Classical.byContradiction
  intro h
  have g' : degreeZero s ls (raiseAt j d) := by
    rw [degreeZero,uses_raised _ n v]
    rwa [degreeZero,uses_raised _ n u] at g
  have r := low _ ⟨n,e,g',(bit_ne (doubled_bit n e _)).mp h⟩
  rw [bill_raise w _ n u,bill_raise w _ n v] at r
  omega

theorem cheaper_zero {i : S} {w : S → Nat} (h : MinBill w s ls (raiseAt i d))
    (u : i ∈ s) {a : List S} (m : ∀ j ∈ a, j ∈ s ∧ w j < w i) :
    pulse s ls d a = 0 := by
  induction a with
  | nil => exact pulse_zero ..
  | cons j a ih =>
    obtain ⟨y,b⟩ := m j List.mem_cons_self
    rw [show j::a = [j]++a from rfl,pulse_add,cheap_off h u y b,
        ih (fun l p => m l (List.mem_cons_of_mem _ p)),zero_add]

theorem buy {i : S} {w : S → Nat} (h : MinBill w s ls (raiseAt i d))
    (u : i ∈ s) {a : List S} (m : ∀ j ∈ a, j ∈ s ∧ w j < w i) :
    MinBill w s ((i::a)::ls) d := by
  have rest := cheaper_zero h u m
  have bit : pulse s ls d [i] = 1 := (pulse_dot h.1.1 ls d u).trans h.1.2.2.2
  have live : LiveFilm s ((i::a)::ls) d :=
    (zip_criterion u h.1 (a:=[i]) (b:=a) (by simpa using u) (fun j v => (m j v).1)).mpr
      (by rw [bit,rest]; exact one_nz)
  refine ⟨live,?_⟩
  intro t e
  obtain ⟨j,k,r⟩ := resupply e
  have z := h.2 _ r
  have y : j ∈ s := e.2.1 _ List.mem_cons_self _ k
  rw [bill_raise _ _ h.1.1 u,bill_raise _ _ h.1.1 y] at z
  rcases List.mem_cons.mp k with rfl|b
  · omega
  have t0 := (m j b).2
  omega

end Xinghan.Marked
