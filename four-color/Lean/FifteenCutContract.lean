import FifteenCutLinear

/-!
任意非空后续上的全部奇偶读数恰好由九格二元表给出。两段接合时中间地址必须相同。
-/
namespace Xinghan.Marked.Cut

open Wheel

def row (f : Nat → Bool) := f 0 ^^ f 1 ^^ f 2

theorem parity {s : Strip} (a : s≠[]) : decide (solo s=1) = row (back s) := by
  have l := at_most_two a
  unfold solo row
  unfold fixed at *
  cases z : back s 0 <;> cases o : back s 1 <;> cases t : back s 2 <;> simp_all

theorem bridge {k} (a : k≤2) (u v : Strip) :
    back (u++v) k=row (fun j => entry k j u && entry j k v) := by
  rw [back,flow_join]
  cases h : flow u k with
  | none => simp [row,entry,h]
  | some w =>
    have b := within a h
    rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl <;> simp [row,entry,h]

def contract (f g : Nat → Nat → Bool) :=
  row (fun i => row (fun j => f i j && g j i))

def prop (v : Strip) (i j : Nat) := entry i j v

theorem joint (u : Strip) {v : Strip} (b : v≠[]) :
    answer u v=contract (prop u) (prop v) := by
  have n : u++v≠[] := by simp [b]
  rw [answer,parity n]
  unfold contract
  change (back (u++v) 0 ^^ back (u++v) 1 ^^ back (u++v) 2)=_
  rw [bridge (by decide),bridge (by decide),bridge (by decide)]
  rfl

theorem row_add (f g : Nat → Bool) :
    row (fun i => f i ^^ g i)=(row f ^^ row g) := by
  have swap (a b c d : Bool) : (a ^^ b ^^ (c ^^ d))=(a ^^ c ^^ (b ^^ d)) := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  simp only [row]
  rw [swap (f 0) (g 0),swap (f 0 ^^ f 1) (g 0 ^^ g 1)]

theorem contraction (f g h : Nat → Nat → Bool) :
    contract (fun i j => f i j ^^ g i j) h=(contract f h ^^ contract g h) := by
  have q (a b c : Bool) : ((a ^^ b) && c)=((a && c) ^^ (b && c)) := by
    cases c <;> simp
  simp only [contract,q,row_add]

theorem summary (s : List Strip) {q : Strip} (h : q≠[]) :
    combined s q=contract (table s) (prop q) := by
  induction s with
  | nil => simp [combined,sum,contract,table,row]
  | cons u s ih =>
    change (answer u q ^^ combined s q)=contract (fun i j => prop u i j ^^ table s i j) _
    rw [joint u h,ih,contraction]

theorem same_table (s t : List Strip) :
    (∀ i j, i≤2 → j≤2 → table s i j=table t i j) ↔
      ∀ q : Strip, q≠[] → combined s q=combined t q := by
  constructor
  · intro e q b
    rw [summary s b,summary t b]
    simp only [contract,row]
    repeat' first | rw [e _ _ (by decide) (by decide)] | rfl
  intro h i j a b
  rw [←extract a b,←extract a b]
  exact h _ (fun z => by have l := pin_size j i;rw [z] at l;cases l)

end Xinghan.Marked.Cut
