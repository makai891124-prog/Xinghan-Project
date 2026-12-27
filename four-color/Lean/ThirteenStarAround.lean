import ThirteenStarDial

/-! 由整张面表取出一个本位顶点周围的有向角。 -/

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


variable (t : StarRun P Q R j p₀ q₀)

theorem cyclic_next (m : CyclicFace fs a b d) : CyclicFace fs b d a := by
  rcases m with k|k|k
  · exact .inr (.inr k)
  · exact .inl k
  exact .inr (.inl k)

theorem cyclic_side (m : CyclicFace fs a b d) : (d,a) ∈ fs.flatMap sides := by
  apply List.mem_flatMap.mpr
  rcases m with k|k|k
  · exact ⟨_,k,by simp [sides]⟩
  · exact ⟨_,k,by simp [sides]⟩
  exact ⟨_,k,by simp [sides]⟩

theorem Panel.six_patch (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (bad : ¬DoubleUse G v) (go : P.bothSteps Q ι κ id) (cutting : P.cutPair j ι κ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (hit : P.touches j (a,b,d)) :
    (P.slice Q ι a).patch (P.slice Q ι b) (P.slice Q ι d) ∧
    P.sixFace Q j ι (a,b,d) = (P.slice Q ι a).six (P.slice Q ι b) (P.slice Q ι d) := by
  obtain ⟨ma,mb,md⟩ := P.star_near cutting.1 ab bd da hit
  obtain ⟨ga,_,ra⟩ := P.near_shape Q cutting ma
  obtain ⟨gb,_,rb⟩ := P.near_shape Q cutting mb
  obtain ⟨gd,_,rd⟩ := P.near_shape Q cutting md
  obtain ⟨left,right⟩ := P.slice_route Q ι ab bd da
  obtain ⟨_,_,_,_,h⟩ := cutting.2
  obtain ⟨fwd,rev⟩ := P.slice_travel (Q := Q) bad go (P.row_root cutting.1 h) ab bd da
  rw [← ra,← rb,← rd] at rev
  have t : (P.slice Q ι a).patch (P.slice Q ι b) (P.slice Q ι d) :=
    ⟨ga,gb,gd,left,right,fwd,rev⟩
  refine ⟨t,?_⟩
  simp only [sixFace,P.six_near Q cutting ma mb,P.six_near Q cutting mb md,
    P.six_near Q cutting md ma,ViewPair.six]

abbrev StarRun.front (t : StarRun P Q R j p₀ q₀) (u : V) := P.slice Q t.ι u

def StarRun.blue (u : V) := P.onBit j u ∧ (t.front u).now.lb

theorem StarRun.blue_half (on : P.onBit j u) : t.blue u ∨ t.flip.blue u := by
  rcases P.row_marked t.cut_pair on with ⟨a,_⟩|⟨_,b⟩
  · exact .inl ⟨on,a⟩
  rw [P.same_part _ t.k t.h'] at b
  exact .inr ⟨on,b⟩

theorem StarRun.blue_exclusive (p : t.blue u) : ¬t.flip.blue u := by
  have e := P.interchange t.out t.ne t.h t.k t.h' (.inl p.1)
  exact fun q => (Frame.ex_blue e p.2).2 q.2.1

theorem StarRun.blue_step (p : t.blue u) (on : P.onBit j z) (e : (cut G v).edge u z) :
    t.flip.blue z := by
  rcases t.blue_half on with h|h
  · obtain ⟨η,a⟩ := p.2.1
    obtain ⟨δ,b⟩ := h.2.1
    exact ((valid (pin := lanePin x l) P.proper (t.ι η)).1 _ _ e
      (a.trans ((P.row_const t.h on η δ).trans b).symm)).elim
  exact h

theorem StarRun.aligned (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (m : CyclicFace fs a b d)
    (hit : P.touches j (a,b,d)) :
    (t.front a).aligned (t.front b) (t.front d)
      (t.flip.front a) (t.flip.front b) (t.flip.front d) := by
  obtain ⟨ab,bd,da⟩ := edges_of_cyclic surf m
  obtain ⟨q,hq⟩ := P.six_patch Q t.bad t.go t.cut_pair ab bd da hit
  obtain ⟨r,hr⟩ := P.six_patch R t.bad t.go' t.flip.cut_pair ab bd da hit
  refine ⟨t.pair ab bd da hit,q,r,?_⟩
  have k := t.full_cyclic ((t.tight surf).mp len) m hit
  change P.sixFace Q j t.ι (a,b,d) + P.sixFace R j t.ι' (a,b,d) = 2 at k
  rw [hq,hr] at k
  exact k

theorem StarRun.root_mark (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (m : CyclicFace fs u z w)
    (p : t.blue u) : (t.front u).mid.rootD := (t.contact surf len p.1 m p.2).2

theorem StarRun.front_bc (on : P.onBit j u) : (t.front u).now.bc := by
  rcases P.row_marked t.cut_pair on with k|k
  · exact .inl k.1.1
  exact .inr k.1.1

end Xinghan.Joint
