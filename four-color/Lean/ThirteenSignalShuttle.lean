import ThirteenSignalRead

/-! 四列允许不同的两两来回。固定三条实际箭头，不要求第四列接回第一列。 -/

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

structure Shuttle (P : Panel G v x l f c) (Q : Panel G v x l f c') where
  first : Bits G v x l c
  second : Bits G v x l c'
  third : Bits G v x l c
  fourth : Bits G v x l c'
  one : P.half first = Q.start second
  two : Q.half second = P.start third
  three : P.half third = Q.start fourth

variable (W : Shuttle P Q)

def Shuttle.log (a : V) : Fifteen.Log :=
  ⟨P.phaseOf W.first W.third a (P.pulse15 W.first a),
    (Q.phaseOf W.second W.fourth a (P.pulse15 W.third a)).turn,
    Q.pulse15 W.second a⟩

theorem Shuttle.middle (a : V) :
    (W.log a).mid =
      (Strip.mk (Q.front15 W.second a) (P.back15 W.third a) (Q.pulse15 W.second a)).reversed := by
  simp only [log,Log.mid,Phase.turn_in]
  rfl

theorem Strip.allowed_rev15 {s : Strip} (h : s.allowed) : s.reversed.allowed := by
  simp only [Strip.allowed,Strip.reversed] at *
  grind only

def Shuttle.blocked := P.stall W.first ∧ Q.stall W.second ∧ P.stall W.third

theorem Shuttle.valid (ok : W.blocked) (m : a ∈ l) : (W.log a).valid := by
  refine ⟨P.phase_stable _ _ _ _,Phase.turn_stable (Q.phase_stable _ _ _ _),?_,?_,?_⟩
  · exact (P.segment15 (Q := Q) ok.1 ok.2.1 W.one m).legal (P.film_flow ok.1 a)
  · exact Strip.allowed_rev15
      ((P.segment15 (Q := Q) ok.2.2 ok.2.1 W.three m).legal (P.film_flow ok.2.2 a))
  rw [W.middle]
  exact Strip.allowed_rev15
    ((Q.segment15 (Q := P) ok.2.1 ok.1 W.two m).legal (Q.film_flow ok.2.1 a))

theorem Panel.strip_edge (P : Panel G v x l f c) (p : P.stall σ) (q : Q.stall ρ)
    (go : P.half σ = Q.start η) (e : (cut G v).edge a b) :
    Strip.clear ⟨P.front15 σ a,Q.back15 η a,P.pulse15 σ a⟩
      ⟨P.front15 σ b,Q.back15 η b,P.pulse15 σ b⟩ := by
  obtain ⟨m,n⟩ := P.finite.2 _ _ e
  exact (P.segment15 (Q := Q) p q go m).separated (P.segment15 (Q := Q) p q go n)
    (P.film_flow p a) (P.film_flow p b) (P.film_edge p e)

theorem Shuttle.edge (ok : W.blocked) (e : (cut G v).edge a b) :
    (W.log a).edge (W.log b) := by
  refine ⟨P.phase_edge _ _ e,Phase.turn_beside (Q.phase_edge _ _ e),
    P.strip_edge (Q := Q) ok.1 ok.2.1 W.one e,?_,?_⟩
  · exact Strip.reverse_clear (P.strip_edge (Q := Q) ok.2.2 ok.2.1 W.three e)
  rw [W.middle,W.middle]
  exact Strip.reverse_clear (Q.strip_edge (Q := P) ok.2.1 ok.1 W.two e)

theorem Shuttle.triangle (ok : W.blocked) (ab : (cut G v).edge a b)
    (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (W.log a).face (W.log b) (W.log d) :=
  ⟨W.valid ok (P.finite.2 _ _ ab).1,W.valid ok (P.finite.2 _ _ bd).1,
    W.valid ok (P.finite.2 _ _ da).1,W.edge ok ab,W.edge ok bd,W.edge ok da⟩

end Xinghan.Joint
