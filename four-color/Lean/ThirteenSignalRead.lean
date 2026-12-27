import ThirteenSignalFilm

/-! 把首帧和倒读前一帧都还原为实际色名。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}

open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}

open Fifteen
variable {η ρ : Bits G v x l c'} {s t : Prop}

def Panel.front15 (P : Panel G v x l f c) (σ : Bits G v x l c) (a : V) : Sight :=
  ⟨(P.frame a).ad,P.duoLow σ a⟩

def Panel.back15 (P : Panel G v x l f c) (σ : Bits G v x l c) (a : V) : Sight :=
  ⟨(P.frame a).ad,P.duoLow σ a ↔ (P.frame a).root⟩

def Panel.pulse15 (P : Panel G v x l f c) (σ : Bits G v x l c) (a : V) :=
  P.film σ a 1 = D

theorem Panel.front15_read (P : Panel G v x l f c) (h : P.stall σ) (a : V) :
    ((P.front15 σ a).d ↔ P.film σ a 0 = D) ∧
    ((P.front15 σ a).ac ↔ P.film σ a 0 = A ∨ P.film σ a 0 = C) := by
  have e : f (P.film σ a 0) = P.start σ a := by
    have m := valid (pin := lanePin x l) P.proper σ
    exact Fixed.role5_spec P.wheel m.1 (Twin.chart_of_same P.chart m.2.1) h 0 (by decide) a
  have k (i : Ink) : P.film σ a 0 = i ↔ P.start σ a = f i :=
    ⟨fun t => e.symm.trans (congrArg f t),fun t => P.chart.separate (e.trans t)⟩
  obtain ⟨r,_,t,d⟩ := P.snap_read σ a
  have g := P.snap_ad σ a
  have s := P.snap_single σ a
  simp only [front15,duoLow,Sight.d,Sight.ac,k,Frame.single,Frame.good,Frame.ad,Frame.bc] at *
  grind only

theorem Panel.back15_read (P : Panel G v x l f c) (h : P.stall σ) (q : Q.stall ρ)
    (go : P.half σ = Q.start η) (m : a ∈ l) :
    ((Q.back15 η a).d ↔ P.film σ a 4 = C) ∧
    ((Q.back15 η a).ac ↔ P.film σ a 4 = A ∨ P.film σ a 4 = D) := by
  have z := valid (pin := lanePin x l) P.proper σ
  have step : Roles.Step (P.film σ a 4) (P.film σ a 5) (Fixed.runHit G v x f (P.start σ) 4 a) :=
    Fixed.role5_step P.wheel z.1 (Twin.chart_of_same P.chart z.2.1) h a 4 (by decide)
  have five : f (P.film σ a 5) = Q.start η a := by
    rw [← go,Panel.half,Fixed.back5,ite_eq_left m]
    rfl
  have rd (k : Ink) : P.film σ a 5 = k ↔ Q.start η a = f k :=
    ⟨fun u => five.symm.trans (congrArg f u),fun u => P.chart.separate (five.trans u)⟩
  have hit := P.root_five15 Q h
    ((congrArg mask go).trans (valid (pin := lanePin x l) Q.proper η).2.2) q m
  have u := previous_two step
  have v := (Ten.links step).1
  obtain ⟨lA,lB,_,lD⟩ := Q.snap_read η a
  rw [rd A,rd D,←hit,←lA,←lD] at u
  rw [rd B,←lB] at v
  have g := Q.snap_ad η a
  have s := Q.snap_single η a
  have r : (Q.frame a).root → (Q.frame a).ad := fun t => t.2.1
  simp only [back15,duoLow,Sight.d,Sight.ac,Frame.single,Frame.good,
    Frame.ad,Frame.bc] at *
  grind only

theorem Panel.segment15 (P : Panel G v x l f c) (h : P.stall σ) (q : Q.stall ρ)
    (go : P.half σ = Q.start η) (m : a ∈ l) :
    Fifteen.Strip.Seen ⟨P.front15 σ a,Q.back15 η a,P.pulse15 σ a⟩ (P.film σ a) := by
  obtain ⟨u,z⟩ := P.front15_read h a
  obtain ⟨p,q⟩ := P.back15_read (Q := Q) h q go m
  exact ⟨u,z,p,q,Iff.rfl⟩

end Xinghan.Joint
