import ThirteenInnerRow

/-! 同一行的返回末帧必属于整批返回末帧。 -/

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

theorem Panel.snap_in (P : Panel G v x l f c) [Nonempty α] (φ : α → Bits G v x l c)
    (i : α) (d : V) :
    ((P.snap (φ i) d).prevBC → (P.lastPart φ d).prevBC) ∧
    ((P.snap (φ i) d).prevAD → (P.lastPart φ d).prevAD) := by
  have eq := Frame.tint_root _ _ (P.frame_good d) (P.part_sub φ d)
  have eq' := Frame.tint_root _ _ (P.frame_good d) (P.part_sub (fun _ : Unit => φ i) d)
  have sub (k : Ink) (e : P.start (φ i) d = f k) : ∃ u, P.start (φ u) d = f k := ⟨i,e⟩
  simp only [snap,lastPart,Frame.prevBC,Frame.prevAD,Frame.prevA,Frame.prevC,eq,eq']
  simp [Frame.tint,part]
  grind only

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.inner_choice (h : P.inward j d) :
    (∀ η, (P.snap (run.ι η) d).a ∧ ¬(P.snap (run.κ η) d).prevBC) ∨
    (∀ η, (P.snap (run.ι η) d).d ∧ ¬(P.snap (run.κ η) d).prevAD) := by
  obtain ⟨θ,hd,w⟩ := run.inner_read h
  obtain ⟨_,_,bc,ad⟩ := run.prev_read hd
  have g : (run.view θ d).now.good := (P.part_sub run.ι d).1
  have same (i) : (P.snap (run.ι i) d).a ∨ (P.snap (run.ι i) d).d := by
    have z : (P.part run.ι d).ad := w.2.1
    have r := (Frame.subset_ad (P.frame_good d) (P.part_sub run.ι d)).mp z
    exact (Frame.subset_ad (P.frame_good d) (P.snap_sub _ d)).mpr r
  have l (i) (m : (P.snap (run.ι i) d).a) : (run.view θ d).now.a :=
    ⟨i,(P.snap_read _ d).1.mp m⟩
  have r (i) (m : (P.snap (run.ι i) d).d) : (run.view θ d).now.d :=
    ⟨i,(P.snap_read _ d).2.2.2.mp m⟩
  have x := g.mp w.2.1
  rcases w.2.1 with a|z
  · have t : ¬ (run.view θ d).now.d := fun s => w.2.2 ⟨a,s⟩
    left
    intro η
    refine ⟨(same η).resolve_right (fun e => t (r _ e)),fun s => ?_⟩
    have := bc.mp ((P.snap_in run.κ η d).1 s)
    exact this.elim (fun y => y.elim (fun n => n.2 w) (fun n => t n.1))
      (fun n => x (.inr n))
  have t : ¬ (run.view θ d).now.a := fun s => w.2.2 ⟨s,z⟩
  right
  intro η
  refine ⟨(same η).resolve_left (fun e => t (l _ e)),fun s => ?_⟩
  have := ad.mp ((P.snap_in run.κ η d).2 s)
  exact this.elim (fun y => y.elim (fun n => t n.1) (fun n => n.2 w))
    (fun n => x (.inl n))
end Xinghan.Joint
