import TreeWide

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {A B C L M N : Shape} {i j k m n : ℕ} {s t w : List ℕ} {x y z : List Digit}

variable {V W S : Finset (List Digit)} {G : Finset Shape}

open Socket
variable {P Q : Socket} {o z₁ z₂ : List Digit}

variable {p q e f : List (ℕ × ℕ)} {D : ℕ}

variable {Z : Shape} {X Y : Stamp}


abbrev Instrument := (ℕ × Stamp) → (ℕ × ℕ) → ℕ

def traceAdvance (n : ℕ) (h : ℕ × Stamp) (a : ℕ × ℕ) : ℕ × Stamp :=
  ((h.1+1) % (n+1), (a :: h.2).take n)

lemma trace_step (n : ℕ) (p : Stamp) (a : ℕ × ℕ) :
    traceState n (p ++ [a]) = traceAdvance n (traceState n p) a := by
  unfold traceState traceAdvance
  simp only [List.length_append,List.length_singleton,List.reverse_append,List.reverse_singleton,
    List.singleton_append,Nat.mod_add_mod]
  cases n <;> simp [List.take_take]

def scanWindow (n : ℕ) (f : Instrument) : (ℕ × Stamp) → Stamp → ℕ
  | _,[] => 0
  | h,a :: ps => f h a + scanWindow n f (traceAdvance n h a) ps

lemma scan_append (n : ℕ) (f : Instrument) (p q r : Stamp) :
    scanWindow n f (traceState n p) (q ++ r) =
      scanWindow n f (traceState n p) q + scanWindow n f (traceState n (p ++ q)) r := by
  induction q generalizing p with
  | nil => simp [scanWindow]
  | cons a t ih =>
    rw [List.cons_append,scanWindow,scanWindow,←trace_step n p a,ih,add_assoc]
    simp only [List.append_assoc,List.singleton_append]

def statistics (n : ℕ) (p : Stamp) (f : Instrument) :=
  scanWindow n f (traceState n []) p

lemma statistics_append (n : ℕ) (f : Instrument) (p q : Stamp) :
    statistics n (p ++ q) f = statistics n p f + scanWindow n f (traceState n p) q := by
  rw [statistics,statistics,scan_append,List.nil_append]

def observation (n : ℕ) (p : Stamp) :=
  (p.length, traceState n p, statistics n p)

theorem same_observation (T : Shape) (p q : Stamp) :
    observation (deg T) (p ++ leftRow T ++ q) =
    observation (deg T) (p ++ rightRow T ++ q) := by
  obtain ⟨h,g⟩ := four_codes T
  rw [h,g]
  apply Prod.ext
  · simp only [observation,List.length_append,tile_len]
  apply Prod.ext
  · change traceState _ _ = traceState _ _
    induction q using List.reverseRecOn with
    | nil => simp only [List.append_nil,←List.append_assoc,tile_state,List.length_append,tile_len]
    | append_singleton u a ih => rw [←List.append_assoc _ u [a],←List.append_assoc _ u [a],trace_step,trace_step,ih]
  funext i
  change statistics _ _ i = statistics _ _ i
  simp only [←List.append_assoc,statistics_append,tile_state,List.length_append,tile_len,Nat.add_mod_right]
  ac_rfl

end Canopy

end Xinghan.Plane
