import FifteenIndependence
import FifteenPentagon

/-!
指定位置的双向条件。旧表上所有放点法给出的偶子图一同控制可否插入。
预订多次拼接时，同一份最低价证书的一颗点不可支付两次。
-/

namespace Xinghan.Marked

variable {S : Type} [DecidableEq S] {s : List S} {ls : List (List S)} {a b : List S}

def feasible (s : List S) (ls : List (List S)) := ∃ d, LiveFilm s ls d

theorem fixed_port (x : ∀ j ∈ a, j ∈ s) (y : ∀ j ∈ b, j ∈ s) :
    feasible s ((a++b)::ls) ↔
      ∃ i ∈ a++b, ∃ d, LiveFilm s ls (raiseAt i d) ∧ pulse s ls d a ≠ pulse s ls d b := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨i,m,f⟩ := resupply h
    have e := h.2.1 (a++b) List.mem_cons_self i m
    exact ⟨i,m,d,f,(zip_criterion e f x y).mp h⟩
  rintro ⟨i,m,d,f,r⟩
  have e := (List.mem_append.mp m).elim (x i) (y i)
  exact ⟨d,(zip_criterion e f x y).mpr r⟩

theorem fixed_cycle {E : Type} {f : E → List S} {fs : List (Star E)}
    (k : fits fs f ls = true) {u v : E}
    (x : ∀ j ∈ f u, j ∈ s) (y : ∀ j ∈ f v, j ∈ s) :
    feasible s ((f u ++ f v)::ls) ↔
      ∃ i ∈ f u ++ f v, ∃ d, LiveFilm s ls (raiseAt i d) ∧
        EvenAt fs (pulseMask s ls d f) ∧ pulseMask s ls d f u ≠ pulseMask s ls d f v := by
  rw [fixed_port x y]
  constructor
  · rintro ⟨i,m,d,h,r⟩
    refine ⟨i,m,d,h,pulse_even k s d,?_⟩
    have t := pulse_bit h.1 h.2.1 d x
    have z := pulse_bit h.1 h.2.1 d y
    unfold pulseMask
    rcases t with p|p <;> rcases z with q|q <;> rw [p,q] at r ⊢ <;>
      first | exact False.elim (r rfl) | decide
  rintro ⟨i,m,d,h,_,r⟩
  refine ⟨i,m,d,h,?_⟩
  intro e
  apply r
  rw [pulseMask,pulseMask,e]

theorem infeasible_suffix (t : List (List S)) (h : ¬feasible s ls) :
    ¬feasible s (t++ls) := by
  induction t with
  | nil => exact h
  | cons a t ih =>
    rintro ⟨_,v⟩
    obtain ⟨_,_,f⟩ := resupply v
    exact ih ⟨_,f⟩

def reserve : List (S × List S) → (S → Nat) → S → Nat
  | [], d => d
  | (i,_)::p, d => raiseAt i (reserve p d)

def purchase : List (S × List S) → List (List S) → List (List S)
  | [], l => l
  | (i,a)::p, l => purchase p ((i::a)::l)

def priority (s : List S) (w : S → Nat) (p : List (S × List S)) :=
  ∀ m ∈ p, m.1 ∈ s ∧ ∀ j ∈ m.2, j ∈ s ∧ w j < w m.1

theorem buy_many {w : S → Nat} {p : List (S × List S)} {d : S → Nat}
    (ok : priority s w p) (h : MinBill w s ls (reserve p d)) :
    MinBill w s (purchase p ls) d := by
  induction p generalizing ls with
  | nil => exact h
  | cons m p ih =>
    obtain ⟨i,a⟩ := m
    obtain ⟨r,b⟩ := ok (i,a) List.mem_cons_self
    exact ih (fun z e => ok z (List.mem_cons_of_mem _ e)) (buy h r b)

theorem spare_count {w : S → Nat} {p : List (S × List S)} {d : S → Nat}
    (ok : priority s w p) (h : MinBill w s ls (reserve p d)) :
    timesUsed s d + ls.length + p.length = 2*s.length ∧
    doubled s (purchase p ls) d = 1 := by
  have z := (buy_many ok h).1
  have len (u : List (S × List S)) (l : List (List S)) : (purchase u l).length = l.length + u.length := by
    induction u generalizing l with
    | nil => rfl
    | cons m u ih =>
      obtain ⟨i,a⟩ := m
      rw [purchase,ih,List.length_cons,List.length_cons]
      omega
  have a := z.2.2.1
  rw [degreeZero,len,← Nat.add_assoc] at a
  exact ⟨a,z.2.2.2⟩

end Xinghan.Marked
