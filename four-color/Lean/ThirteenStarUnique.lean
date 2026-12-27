import ThirteenStarNoTwo

/-! 由每个点的下界和每批的总数得到两个实际顶点。 -/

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

def Seen (fs : List (Face V)) (u : V) := ∃ a b, CyclicFace fs u a b

theorem StarRun.four_min (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (m : Seen fs u) :
    4 ≤ P.degreeAD fs u := by
  obtain ⟨a,b,z⟩ := m
  have h := t.small_or_six surf len p z
  have k := t.no_two surf len p z
  omega

theorem StarRun.unique_blue (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (m : Seen fs u)
    (q : t.blue z) (n : Seen fs z) : u = z := by
  have f := t.four_min surf len p m
  have g := t.four_min surf len q n
  have h := t.share surf len p q
  split at h <;> first | assumption | omega

theorem StarRun.aim_arrow {k : Int}
    (m : P.nearBit j b) (h : (t.front a).aim (t.front b) (t.front d) k) : t.claim (a,b) := by
  obtain ⟨a₁,b₁,_⟩ := h
  have ad : (P.frame a).ad := by
    rcases a₁ with ⟨⟨η,f⟩,_⟩|⟨⟨η,f⟩,_⟩
    · exact .inl ⟨_,f⟩
    exact .inr ⟨_,f⟩
  have on : P.onBit j b := by
    rcases m with on|⟨nb,_⟩
    · exact on
    obtain ⟨η,f⟩ := b₁.1
    exact ((P.frame_good _).mp nb (.inl ⟨_,f⟩)).elim
  exact ⟨⟨on,b₁⟩,ad⟩

theorem StarRun.has_arrow {e' : Face V} (surf : Surface (cut G v).edge x fs)
    (m : e' ∈ P.star j fs) (h : t.mark e' = 2) : ∃ s ∈ sides e', t.claim s := by
  obtain ⟨a,b,d⟩ := e'
  obtain ⟨y,k⟩ := List.mem_filter.mp m
  obtain ⟨ab,bd,da⟩ := surf.1 _ y
  obtain ⟨ma,mb,md⟩ := P.star_near t.out ab bd da (of_decide_eq_true k)
  have l := (t.law ab bd da).2.2.1 (show 0 < t.mark (a,b,d) by omega)
  rcases l with q|q|q
  · exact ⟨(a,b),by simp [sides],t.aim_arrow mb q⟩
  · exact ⟨(b,d),by simp [sides],t.aim_arrow md q⟩
  exact ⟨(d,a),by simp [sides],t.aim_arrow ma q⟩

theorem StarRun.arrow_seen {s : Edge V} (h : s ∈ fs.flatMap sides) (cl : t.claim s) :
    Seen fs s.2 ∧ t.blue s.2 := by
  obtain ⟨a,b⟩ := s
  obtain ⟨d,m⟩ := face_of_side h
  exact ⟨⟨_,_,m⟩,cl.1⟩

theorem StarRun.find_blue (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) : ∃ u, Seen fs u ∧ t.blue u := by
  have k := t.half_hits surf len
  unfold hits at k
  obtain ⟨e,h⟩ := List.exists_mem_of_length_pos (by omega :
    0 < ((P.star j fs).filter (fun e => t.mark e == 2)).length)
  obtain ⟨m,hit⟩ := List.mem_filter.mp h
  obtain ⟨s,r,c⟩ := t.has_arrow surf m (eq_of_beq hit)
  exact ⟨_,t.arrow_seen (List.mem_flatMap.mpr ⟨_,(List.mem_filter.mp m).1,r⟩) c⟩

theorem StarRun.six_here (surf : Surface (cut G v).edge x fs)
    (len : (P.star j fs).length = 12) (p : t.blue u) (m : Seen fs u) :
    P.degreeAD fs u = 6 := by
  have count (L : List (Face V)) (sub : L ⊆ fs) :
      t.hits L ≤ P.degreeAD L u := by
    induction L with
    | nil => simp [hits,Panel.star,Panel.degreeAD,Panel.entries]
    | cons e l ih =>
      have y := sub List.mem_cons_self
      have k := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have plus : P.touches j e → t.mark e = 2 →
          0 < ((sides e).filter (fun z => decide (P.into u z))).length := by
        intro hit pos
        obtain ⟨s,r,c⟩ := t.has_arrow surf (List.mem_filter.mpr ⟨y,decide_eq_true hit⟩) pos
        obtain ⟨mz,bz⟩ := t.arrow_seen (List.mem_flatMap.mpr ⟨_,y,r⟩) c
        have eq := t.unique_blue surf len bz mz p m
        exact List.length_pos_of_mem (List.mem_filter.mpr ⟨r,decide_eq_true ⟨eq,c.2⟩⟩)
      unfold hits Panel.star Panel.degreeAD Panel.entries at k ⊢
      rw [List.flatMap_cons,List.filter_append,List.length_append]
      by_cases r : P.touches j e <;> by_cases n : t.mark e = 2 <;>
        simp [r,n] at k ⊢ <;> first | omega | (have q := plus r n; omega)
  have hi := t.share surf len p p
  have lo := count _ (fun _ m => m)
  rw [t.half_hits surf len] at lo
  omega

end Xinghan.Joint
