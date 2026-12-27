import ThirteenStreams

/-!
# 两个相反方向的四列中，至多两列逐点完整

只要有两个方向的真实流量就能使用这条判据。无需某一行走满两轮。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube Stuck5 runRole runHit paletteAt)
open Xinghan.Twin (K)
open Xinghan.Ten (border Time Follows)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {M N S : List (V → Color)} {p₁ p₂ : V → Color}


variable {α β : Type}

theorem Panel.reindex_part (P : Panel G v x l f c) (φ : α → Bits G v x l c)
    {t : β → α} (sur : Function.Surjective t) :
    P.part (φ ∘ t) = P.part φ := by
  funext a
  have get (k : Ink) : (∃ i, P.start ((φ ∘ t) i) a = f k) ↔ ∃ i, P.start (φ i) a = f k := by
    refine ⟨fun ⟨i,h⟩ => ⟨t i,h⟩,?_⟩
    rintro ⟨j,h⟩
    obtain ⟨i,rfl⟩ := sur j
    exact ⟨i,h⟩
  exact Frame.expand ⟨get A,get B,get C,get D,Iff.rfl⟩

variable [Nonempty α] [Nonempty β]

/-- 只把索引放到同一乘积上。没有声称任意两份实现能拼成十步。 -/
theorem Panel.unmatched (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (φ : α → Bits G v x l c) (ψ : β → Bits G v x l c)
    (fo : P.takeoff Q (P.part φ)) (fi : P.land Q Q.frame)
    (ba : Q.takeoff P Q.frame) (bi : Q.land P (P.lastPart ψ)) :
    ¬ ∀ a ∈ l, ((P.frame a).columns (P.part φ a) (P.part ψ a)).overlap := by
  have left : Function.Surjective (@Prod.fst α β) :=
    fun i => ⟨(i,Classical.choice inferInstance),rfl⟩
  have right : Function.Surjective (@Prod.snd α β) :=
    fun j => ⟨(Classical.choice inferInstance,j),rfl⟩
  have el := P.reindex_part φ left
  have er := P.reindex_part ψ right
  have h : P.streams Q (φ ∘ Prod.fst) (ψ ∘ Prod.snd) := by
    refine ⟨by rw [el]; exact fo,fi,ba,?_⟩
    have eq : P.lastPart (ψ ∘ (@Prod.snd α β)) = P.lastPart ψ := by
      funext a
      simp only [lastPart,er]
    rw [eq]
    exact bi
  intro ok
  exact P.stream_gap Q rim h (by unfold compatible; rw [el,er]; exact ok)

theorem Frame.one_full {m k n : Frame} (hm : m.good) (hk : k.subset m) (hn : n.subset m)
    (full : k = m ∨ n = m) : (m.columns k n).overlap := by
  simp only [Window.overlap,columns,twisted,subset,good,ad,bc] at *
  grind only

theorem Panel.no_three (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) [Nonempty (P.departure Q)] [Nonempty (Q.departure P)]
    (fi : Q.representedBy (P.arrivals Q)) (ba : Q.representedBy (Q.traffic P)) :
    ¬ P.representedBy (P.traffic Q) ∧ ¬ P.representedBy (Q.arrivals P) := by
  have p := P.some_five Q
  have q := Q.some_five P
  have arrive := P.full_land Q q fi
  have leave := Q.full_takeoff P ba
  constructor
  · intro fo
    apply P.unmatched Q rim id (Q.landingCode P) (P.full_takeoff Q fo) arrive leave
      (Q.actual_land P p)
    exact fun a _ => Frame.one_full (P.frame_good a) (P.part_sub id a)
      (P.part_sub _ a) (.inl rfl)
  intro bi
  have got : Q.land P (P.lastPart id) := by
    refine ⟨p,fun a => Frame.tint_root _ _ (P.frame_good a) (P.part_sub id a),?_⟩
    intro a k
    have read : (P.lastPart id a).fieldAt k ↔ P.can a k := by cases k <;> rfl
    exact read.trans (bi a k)
  apply P.unmatched Q rim (P.startCode Q) id (P.actual_takeoff Q) arrive leave got
  exact fun a _ => Frame.one_full (P.frame_good a) (P.part_sub _ a)
    (P.part_sub id a) (.inr rfl)

theorem Panel.thin_reverse (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (big : P.tilt Q) (pos : 0 < (Q.traffic P).length) :
    ¬ Q.representedBy (Q.traffic P) ∧ ¬ P.representedBy (Q.arrivals P) := by
  letI := Q.departure_nonempty P pos
  letI := P.departure_nonempty Q (by have := big.1; omega)
  obtain ⟨out',in'⟩ := P.tilt_reads Q big
  exact ⟨fun h => (P.no_three Q rim in' h).1 out',
    fun h => (Q.no_three P rim h out').2 in'⟩

end Xinghan.Joint
