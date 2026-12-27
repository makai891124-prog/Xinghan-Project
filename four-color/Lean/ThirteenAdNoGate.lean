import ThirteenAdLeg

/-! 一套统一标记令每张三角面抵消，但没有改变边界总量二。由此排除整类边端。 -/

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


variable {run : AdRun P Q j p₀ q₀} (S : AdSheet run k)


noncomputable def AdSheet.edge (a b : V) : Int := (S.view a).index (S.view b)

theorem AdSheet.rim : lineSum S.edge (border x) = 2 := by
  have pin (a : Seat) : S.view (x a) = P.see Q (x a) := by
    simp only [view,start,P.far_rim,Frame.relabel_false,P.part_pin,Q.part_pin]
    rfl
  have e (a b : Seat) : S.edge (x a) (x b) = P.sector Q (x a) (x b) := by
    rw [edge,pin,pin]
    rfl
  simpa only [lineSum,border,List.map_cons,List.map_nil,e] using
    P.sector_rim Q (P.all_live_of_bad run.bad (fun _ => false))
      (Q.all_live_of_bad run.bad (fun _ => false))

include S in
theorem AdSheet.impossible (h : RimLaw (cut G v).edge x) : False := by
  have t := h S.edge (fun _ _ => ViewPair.reverse_index _ _)
    (fun _ _ _ m n o => ViewPair.flat_index (S.triangle m n o))
  rw [S.rim] at t
  contradiction

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.no_sync (rim : RimLaw (cut G v).edge x) (wall : P.wallBC j k)
    (out : Q.outBC m) (h : run.synced k m β γ) : False := by
  have r := Q.fixed_rows m β
  have left : P.fixedRange k γ run.ι (ReturnOrder.set m β) :=
    fun η => (h η).1.symm.trans (r η)
  have right : P.fixedRange k γ run.κ (ReturnOrder.set m β) :=
    fun η => (h η).2.symm.trans (r η)
  exact (show AdSheet run k from ⟨wall,_,_,left,right,Q.row_root out r⟩).impossible rim

include run in
theorem AdRun.no_gate (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (e : P.wordStep j k fs a b) : ¬(Q.frame a).gateBC ∧ ¬(Q.frame b).gateBC := by
  obtain ⟨u,w,_⟩ := P.word_sites surf e
  obtain ⟨h,t⟩ := run.word_latch wall surf e
  constructor
  · intro g
    obtain ⟨_,_,_,out,s⟩ := run.sync_gate wall.1 u g (h g)
    exact run.no_sync (surface_rim surf) wall out s
  intro g
  obtain ⟨_,_,_,out,s⟩ := run.sync_gate wall.1 w g (t g)
  exact run.no_sync (surface_rim surf) wall out s


end Xinghan.Joint
