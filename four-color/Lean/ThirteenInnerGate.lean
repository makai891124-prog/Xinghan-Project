import ThirteenInnerClose

/-! 从内侧有向净量提取一个真实面。a 是小块中的外侧 A，b 是外侧 D。 -/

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

def Panel.innerFace (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j k : K G v x l c) (fs : List (Face V)) (a b d : V) :=
  (CyclicFace fs b a d ∨ CyclicFace fs a b d) ∧ P.onBit k a ∧ P.onBit k b ∧ P.inward j d ∧
  (Q.frame a).la ∧ (Q.frame b).ld

theorem inner_edges (surf : Surface (cut G v).edge x fs)
    (t : CyclicFace fs b a d ∨ CyclicFace fs a b d) :
    (cut G v).edge b a ∧ (cut G v).edge a d ∧ (cut G v).edge d b := by
  rcases t with t|t
  · exact edges_of_cyclic surf t
  obtain ⟨ab,bd,da⟩ := edges_of_cyclic surf t
  exact ⟨(cut G v).symm ab,(cut G v).symm da,(cut G v).symm bd⟩

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.inner_read (h : P.inward j d) :
    ∃ θ, P.readable j θ d ∧ (run.view θ d).now.root := by
  rcases h with ⟨on,side⟩|⟨fix,side⟩
  · have u := (Frame.subset_ad (P.frame_good d) (P.part_sub run.ι d)).mpr
      (run.relation _ on).1
    exact ⟨true,.inl on,side,u,(run.pair_value on).2.2⟩
  have m := P.anchor_off (j := j) fix
  refine ⟨false,m,?_⟩
  rw [run.view_off m]
  exact ⟨side,fix⟩

include run

theorem AdRun.inner_at (δ : Int) (ht : δ = 0 ∨ δ = 1) (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs) :
    ∃ a b d, P.innerFace Q j k fs a b d ∧ P.markB a = δ ∧ CyclicFace fs b a d := by
  have pos := run.inside_total δ ht wall surf
  apply byContradiction
  intro no
  have aux (us : List (Face V)) (sub : us ⊆ fs.flatMap rotateThree) :
      (us.map (P.insideCharge Q δ j k)).sum ≤ 0 := by
    induction us with
    | nil => simp
    | cons z rest ih =>
      obtain ⟨b,a,d⟩ := z
      have h := rotate_mem.mp (sub List.mem_cons_self)
      have y := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [List.map_cons,List.sum_cons,Panel.insideCharge]
      split
      next e =>
        have n : ¬ ((Q.frame a).transAD (Q.frame b) ∧ P.markB a = δ) :=
          fun f => no ⟨a,b,d,⟨.inl h,e.2.1,e.1,e.2.2,f.1⟩,f.2,h⟩
        simp only [Panel.countAD,Frame.testAD,unitOf,n,ite_false]
        split <;> omega
      omega
  have := aux _ (fun _ m => m)
  omega

theorem AdRun.some_inner (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs) :
    ∃ a b d, P.innerFace Q j k fs a b d := by
  obtain ⟨a,b,d,h,_⟩ := run.inner_at 0 (.inl rfl) wall surf
  exact ⟨a,b,d,h⟩

theorem AdRun.inside_gate (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (h : P.innerFace Q j k fs a b d) : (Q.frame d).gateBC := by
  obtain ⟨t,ka,kb,h,u,z⟩ := h
  obtain ⟨ba,ad,db⟩ := inner_edges surf t
  obtain ⟨θ,hd,w⟩ := run.inner_read h
  have ha := wall.2.2 _ ka
  have hb := wall.2.2 _ kb
  have ok {a} (n : (P.frame a).mobileBC) : P.readable j θ a := by
    cases θ
    · exact P.loose_off run.relation n
    exact .inr (.inl (.inl n.1))
  have y := run.triangle (ok hb) (ok ha) hd ba ad db
  have m := run.view_both (P.loose_off run.relation ha) θ
  have n := run.view_both (P.loose_off run.relation hb) θ
  rw [n,m] at y
  exact ViewPair.inside_third (ViewPair.symm y) ha hb w u z
end Xinghan.Joint
