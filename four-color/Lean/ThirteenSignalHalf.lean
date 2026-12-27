import ThirteenSignalResult

/-! 三块反设恰在十步回返计数的等号上。只检查每份实现都翻向的外侧 BC 位。 -/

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

variable {S : List (V → Color)}

theorem Trio.bouncing (h : Trio P Q R) (bad : ¬DoubleUse G v) (r : P.onlyBC Q R fs)
    (d : V → Color) (ok : P.legal d) : P.fullTen d ↔ mask d = mask c := by
  obtain ⟨_,_,g,t,a,j,_,_,_,_,_,_,flip,_⟩ := r
  constructor
  · intro u
    rcases h.covers d ok with k|k|k
    · exact k
    · obtain ⟨η,rfl⟩ := Q.space_code (Q.space_spec.mpr
        ⟨⟨ok.1,fun _ p => (ok.2 _ p).trans (h.ab _ p).symm⟩,k⟩)
      exact (h.apart (k.symm.trans (u.2.2.symm.trans (R.space_spec.mp (g η)).2))).elim
    obtain ⟨ζ,rfl⟩ := R.space_code (R.space_spec.mpr
      ⟨⟨ok.1,fun _ p => (ok.2 _ p).trans (h.ac _ p).symm⟩,k⟩)
    exact (h.apart ((Q.space_spec.mp (t ζ)).2.symm.trans (u.2.2.trans k))).elim
  intro s
  obtain ⟨σ,rfl⟩ := P.space_code (P.space_spec.mpr ⟨ok,s⟩)
  obtain ⟨τ,e,_⟩ := flip σ
  have y := P.all_live_of_bad bad σ
  exact ⟨y.1,y.2,((congrArg mask e).trans (P.space_spec.mp (P.start_mem τ)).2).trans s.symm⟩

theorem Trio.half_ten (h : Trio P Q R) (bad : ¬DoubleUse G v) (r : P.onlyBC Q R fs)
    (nd : S.Nodup) (full : Full (cut G v).edge (lanePin x l) c S) :
    (P.returns10 S).Perm P.space ∧ 2*(P.returns10 S).length = S.length := by
  have sub : P.returns10 S ⊆ P.space := by
    intro a m
    obtain ⟨t,p⟩ := P.returns10_mem.mp m
    have u := (full a).mp t
    exact P.space_spec.mpr ⟨u,(h.bouncing bad r a u).mp p⟩
  have rev : P.space ⊆ P.returns10 S := by
    intro a m
    obtain ⟨u,k⟩ := P.space_spec.mp m
    exact P.returns10_mem.mpr ⟨(full a).mpr u,(h.bouncing bad r a u).mpr k⟩
  have n : (P.returns10 S).Nodup := nd.filter _
  have len := Nat.le_antisymm (n.length_le_of_subset sub) (P.space_nd.length_le_of_subset rev)
  have eq : (P.space ++ Q.space ++ R.space).length = S.length := by
    have t : (P.space ++ Q.space ++ R.space).Nodup := by
      rw [List.nodup_append,List.nodup_append]
      refine ⟨⟨P.space_nd,Q.space_nd,?_⟩,R.space_nd,?_⟩
      · rintro a m b n rfl
        exact h.left ((P.space_spec.mp m).2.symm.trans (Q.space_spec.mp n).2)
      rintro a m b n rfl
      rcases List.mem_append.mp m with u|u
      · exact h.right ((P.space_spec.mp u).2.symm.trans (R.space_spec.mp n).2)
      exact h.apart ((Q.space_spec.mp u).2.symm.trans (R.space_spec.mp n).2)
    exact Nat.le_antisymm
      (t.length_le_of_subset fun {a} m => (full a).mpr ((h.full a).mp m))
      (nd.length_le_of_subset fun {a} m => (h.full a).mpr ((full a).mp m))
  simp only [List.length_append] at eq
  have g := r.1.1.1
  have m := r.1.1.2.1
  exact ⟨subset_perm_of_nodup n sub len,by omega⟩

def Panel.shortBC (P : Panel G v x l f c) (fs : List (Face V)) :=
  ∀ j a, a ∈ l → P.onBit j a → P.outBC j → P.allFlip j → (P.star j fs).length < 14

theorem Panel.long_BC (r : P.onlyBC Q R fs) (links : ConnectedLinks (cut G v).edge fs)
    (check : P.shortBC fs) : False := by
  obtain ⟨_,_,_,_,a,j,_,_,m,on,_,out,flip,_,_,_,_,_,g,_⟩ := r
  exact Nat.not_lt_of_le (g links) (check j a m on out flip)

theorem Trio.bc_double (h : Trio P Q R)
    (surf : Surface (cut G v).edge x fs) (fill : TriangleSpan (cut G v).edge)
    (links : ConnectedLinks (cut G v).edge fs) (a : P.shortBC fs) (b : Q.shortBC fs)
    (d : R.shortBC fs) : DoubleUse G v := by
  apply byContradiction
  intro bad
  rcases h.three_BC bad surf fill with m|m|m
  · exact Panel.long_BC m links a
  · exact Panel.long_BC m links b
  exact Panel.long_BC m links d

end Xinghan.Joint
