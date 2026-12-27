import ThirteenAdPace

/-! 有向表中逐项恢复有效的外侧三角面，第三点可来自不同的物理位置。 -/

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

def Panel.wordStep (P : Panel G v x l f c) (j k : K G v x l c)
    (fs : List (Face V)) (a b : V) := (a,b) ∈ P.word j k fs

theorem Panel.word_sites (P : Panel G v x l f c) (surf : Surface (cut G v).edge x fs)
    (h : P.wordStep j k fs a b) :
    P.onBit k a ∧ P.onBit k b ∧ (cut G v).edge a b := by
  obtain ⟨l,r,_,_,f⟩ := P.word_mem.mp h
  exact ⟨l,r,(edges_of_cyclic surf f).1⟩

theorem Panel.split_word (P : Panel G v x l f c) (rel : P.adSign j p₀ q₀)
    (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs) :
    ∃ xs, SplitInto (P.wordStep j k fs) (P.word j k fs) xs := by
  have bal : EndBalance (P.word j k fs) (x p) (x p) := fun g => by
    rw [P.word_balanced rel wall surf, Int.sub_self]
  exact bal.decompose (fun _ _ h => h)

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.control_out (on : P.onBit j d) (side : P.rSide d) :
    (run.view true d).now.anchoredAD ∧ ¬(run.view true d).now.side := by
  have t := run.relation _ on
  have ad := (Frame.subset_ad (P.frame_good d) (P.part_sub run.ι d)).mpr t.1
  exact ⟨⟨ad,(run.pair_value on).2.2⟩,fun n => n side⟩

theorem AdRun.face_arc (wall : P.wallBC j k)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (l : P.onBit k a) (r : P.onBit k b) (hit : P.focus j d) :
    ∃ θ, (run.view θ a).OnArc (run.view θ b) (run.view θ d) := by
  have u := wall.2.2 _ l
  have z := wall.2.2 _ r
  have x := P.loose_off run.relation u
  have y := P.loose_off run.relation z
  have i (s : Bool) : (run.view s a).now.mobileBC := by rw [run.view_both x]; exact u
  have g (s : Bool) : (run.view s b).now.mobileBC := by rw [run.view_both y]; exact z
  rcases hit with ⟨on,side⟩|⟨fix,side⟩
  · obtain ⟨m,n⟩ := run.control_out on side
    exact ⟨true,run.triangle (.inr (.inl (.inl u.1))) (.inr (.inl (.inl z.1)))
      (.inl on) ab bd da,i _,g _,m,n⟩
  have no := P.anchor_off (j := j) fix
  refine ⟨false,run.triangle x y no ab bd da,i _,g _,?_,?_⟩ <;> rw [run.view_off no]
  · exact fix
  exact side

include run in
theorem AdRun.step_arc (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (e : P.wordStep j k fs a b) :
    ∃ u z w : ViewPair, u.OnArc z w ∧ u.mid = Q.frame a ∧ z.mid = Q.frame b := by
  obtain ⟨l,r,d,hit,t⟩ := P.word_mem.mp e
  obtain ⟨ab,bd,da⟩ := edges_of_cyclic surf t
  obtain ⟨θ,m⟩ := run.face_arc wall ab bd da l r hit
  exact ⟨_,_,_,m,rfl,rfl⟩

end Xinghan.Joint
