import FifteenWheelAlternating

/-!
在独立圆盘上直接选点。偶数时依次放二、零，奇数时先放一，再按同样办法放。给出任意盘上点数的充要判据。
-/
namespace Xinghan.Marked.Wheel

open Q
variable {α : Type}

theorem pairs_count (k : Nat) : (pairs k).length=2*k ∧ (pairs k).sum=2*k := by
  induction k with
  | zero => simp [pairs]
  | succ k ih => simp [pairs,ih];omega

def plan (n : Nat) := if n%2=1 then 1::pairs (n/2) else pairs (n/2)

theorem count (n : Nat) : (plan n).length=n ∧ (plan n).sum=n := by
  obtain ⟨l,t⟩ := pairs_count (n/2)
  unfold plan
  split <;> simp [l,t] <;> omega

theorem lit {n : Nat} (h : 2≤n) : trace (plan n)=1 := by
  obtain ⟨k,e⟩ : ∃ k, n/2=k+1 := ⟨n/2-1,by omega⟩
  unfold plan
  split <;> simp only [prepend_one,e,pairs_light]

theorem times (s : List α) (d : α → Nat) : timesUsed s d=(s.map d).sum := by
  induction s <;> simp_all [timesUsed]

variable [DecidableEq α]

def fill : List α → List Nat → α → Nat
  | x::s,d::w,j => if j=x then d else fill s w j
  | _,_,_ => 0

theorem placed {s : List α} {w : List Nat} (h : s.Nodup) (l : w.length=s.length) :
    s.map (fill s w) = w := by
  induction s generalizing w with
  | nil => simp_all
  | cons x s ih =>
    cases w with
    | nil => simp at l
    | cons d w =>
      obtain ⟨m,n⟩ := List.nodup_cons.mp h
      rw [List.map_cons,show fill (x::s) (d::w) x=d by simp [fill]]
      have k : s.map (fill (x::s) (d::w))=s.map (fill s w) := by
        apply List.map_congr_left
        intro j a
        rw [fill,ite_eq_right (fun e : j=x => m (e ▸ a))]
      rw [k,ih n (by simpa using l)]

def dots (s : List α) := fill s (plan s.length)

theorem success {x a : α} {s : List α} (h : (x::s).Nodup)
    (e : (x::s).getLast?=some a) (b : 2≤(x::s).length) :
    timesUsed (x::s) (dots (x::s))=(x::s).length ∧
    doubled (x::s) (rim x a s) (dots (x::s))=1 := by
  obtain ⟨l,t⟩ := count (x::s).length
  have p : (x::s).map (dots (x::s))=plan (x::s).length := placed h l
  have g : timesUsed (x::s) (dots (x::s))=(x::s).length := by rw [times,p,t]
  exact ⟨g,by rw [closed_trace h e _ g,p,lit b]⟩

theorem criterion {x a : α} {s : List α} (h : (x::s).Nodup)
    (e : (x::s).getLast?=some a) {d : α → Nat}
    (b : timesUsed (x::s) d=(x::s).length) :
    doubled (x::s) (rim x a s) d=1 ↔
      let ds := strip ((x::s).map d)
      ds≠[] ∧ (zigs ds false false=true ∨ zigs ds true true=true) := by
  rw [closed_trace h e _ b,rises_iff]

end Xinghan.Marked.Wheel
