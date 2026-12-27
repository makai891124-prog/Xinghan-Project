import ThirteenPathCuts

/-! 保留实际边和方向。每个切口都能在同一条路径上取到相应的有向边。 -/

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

variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

variable {m : K G v x l c'} {β γ : Bool}

variable {run : AdRun P Q j p₀ q₀} (line : AdLine run k m)
variable {η ρ : Bits G v x l c'}

variable {es : List (Edge V)}

def alongside (es : List (Edge V)) (a b : V) :=
  (a,b) ∈ es ∨ (b,a) ∈ es

theorem Travel.ring_edge {R : V → V → Prop} (t : Travel R a b es)
    (rev : ∀ {u v}, R u v → R v u) (F : V → Int) (k : Int)
    (ne : lineSum (ringCut F k) es ≠ 0) :
    ∃ u z, alongside es u z ∧ R u z ∧ F u = k ∧ F z = (k + 1)%5 := by
  induction t with
  | here => exact (ne rfl).elim
  | @next a b d es e _ ih =>
    by_cases x : F a = k ∧ F b = (k + 1)%5
    · exact ⟨_,_,.inl List.mem_cons_self,e,x⟩
    by_cases y : F b = k ∧ F a = (k + 1)%5
    · exact ⟨_,_,.inr List.mem_cons_self,rev e,y⟩
    obtain ⟨u,z,r,s,k,g⟩ := ih (by simpa [line_cons,ringCut,unitOf,x,y] using ne)
    exact ⟨u,z,r.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _),s,k,g⟩

theorem Panel.corridor_way (h : Walk (SupportedStep (cut G v) (fun u => (P.frame u).ad))
    (Q.onBit m) d w) : canTravel (P.corridor Q m) d w := by
  induction h with
  | start => exact ⟨[],.here _⟩
  | @step a b path e k ih =>
    obtain ⟨L,t⟩ := ih
    have v : P.corridor Q m a b := ⟨path.ends,k,SupportedStep.direct e⟩
    exact ⟨_,t.join (.next v (.here b))⟩

noncomputable def Panel.rungs (P : Panel G v x l f c) (a : V) := (P.frame a).rung

theorem Panel.rung_zero (P : Panel G v x l f c) (eq : P.rungs a = 0) : (P.frame a).la := by
  simp only [rungs,Frame.rung] at eq
  grind only

theorem Panel.rung_one (P : Panel G v x l f c) (eq : P.rungs a = 1) : (P.frame a).ld := by
  simp only [rungs,Frame.rung] at eq
  grind only

theorem Panel.rung_two (P : Panel G v x l f c) (eq : P.rungs a = 2) : (P.frame a).bc := by
  simp only [rungs,Frame.rung] at eq
  grind only

theorem Panel.rung_four (P : Panel G v x l f c) (eq : P.rungs a = 4) : (P.frame a).lc := by
  simp only [rungs,Frame.rung] at eq
  grind only

include line

theorem AdLine.rung_B (h : P.corridor Q m a b) (s : P.rungs a = 1) (t : P.rungs b = 2) :
    (P.frame b).lb := by
  have ld := P.rung_one s
  have u := Panel.corridor_rev h
  have bc := P.rung_two t
  have y : Q.mStep m b a := ⟨u.1,u.2.1,u.2.2.1,
    u.2.2.2.resolve_left (fun z => (P.frame_good b).mp z.1 bc)⟩
  have r : (P.frame a).perimeter := ⟨⟨.inr ld.1,fun z => ld.2.1 z.1⟩,ld.2.2⟩
  exact ((line.via_outer y bc r).resolve_right (fun z => ld.2.1 z.2.1)).1

end Xinghan.Joint
