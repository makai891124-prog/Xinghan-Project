import SixClosed
import SixSplit

/-!
# 三对端点归约为一个定向的六步闭走

四步闭走与一对反向边并存时，后两条边对任一反对称权的贡献之和为零。
对根路径则用入口定理排除这对边的独立作用。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (Edge Face stamp)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e g h : V}
  {P : Setup G v x l f c} {σ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Face V)}

open Xinghan.Fixed (runHit)

theorem Setup.split6_closed (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.split6 fs i a b d e g h)
    (div : P.divided σ a b d e)
    (closed : lineSum (fun u z => P.syncX σ u * P.syncH σ z - P.syncX σ z * P.syncH σ u)
      (fs.flatMap (P.collarAt i)) = 0) : P.net fs σ i = 0 := by
  obtain ⟨ab,bd,de,ea,_⟩ := P.split6_edges surface R
  obtain ⟨a₀,a₇,d₀,d₇,_⟩ := div
  let W := fun t : Edge V => P.syncX σ t.1 * P.syncH σ t.2 - P.syncX σ t.2 * P.syncH σ t.1
  unfold lineSum at closed
  rw [Ten.perm_sum (R.map W)] at closed
  simp only [W,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at closed
  rw [P.split6_sum hs surface R,P.weight_skew σ b d,P.weight_skew σ e a,
    P.sync_weight hs ab a₀ a₇,P.sync_weight hs (P.collar_symm bd) d₀ d₇,
    P.sync_weight hs de d₀ d₇,P.sync_weight hs (P.collar_symm ea) a₀ a₇]
  omega

theorem Setup.split6_off (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (unique : UniqueSides fs) (R : P.split6 fs i a b d e g h)
    (div : P.divided σ a b d e) :
    ∀ u, P.nearby i u → ¬ runHit G v x f (P.start σ) 3 u := by
  intro u m hit
  obtain ⟨y,own,_⟩ := (P.split6_edges surface R).1.2.2.2
  have mi := P.bc_iff.mpr ⟨y,own⟩
  obtain ⟨z,path,gate⟩ := P.entry_from_rim surface links unique mi (σ := σ) ⟨u,m,hit⟩
  exact P.split6_blocked hs surface R div (P.split6_corner R gate) path

theorem Setup.split6_zero (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (unique : UniqueSides fs) (R : P.split6 fs i a b d e g h) : P.net fs σ i = 0 := by
  apply byContradiction
  intro nz
  have orient {r s t u} (ring : P.split6 fs i r s t u g h) (start : stamp (P.history σ r) 0) :
      P.net fs σ i = 0 := by
    have div := P.split6_divided hs surface ring nz start
    have off := P.split6_off hs surface links unique ring div
    exact P.split6_closed hs surface ring div (P.sync_closed hs surface i off)
  obtain ⟨ab,bd,_⟩ := P.split6_edges surface R
  rcases Ten.zero_edge (P.collar_pair hs ab) (P.collar_avoid hs ab) (P.collar_avoid hs bd) with m|m
  · exact nz (orient R m)
  · exact nz (orient (P.rotate_split6 R) m)

theorem Setup.six_orient (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (unique : UniqueSides fs) (small : (fs.flatMap (P.collarAt i)).length ≤ 6)
    (nz : P.net fs σ i ≠ 0) :
    ∃ a b d e g h, P.ring6 fs i a b d e g h ∧ stamp (P.history σ a) 0 := by
  obtain ⟨a,b,d,e,g,h,ring|split,start⟩ := P.six_cases hs surface links small nz
  · exact ⟨a,b,d,e,g,h,ring,start⟩
  · exact (nz (P.split6_zero hs surface links unique split)).elim

end Xinghan.Joint
