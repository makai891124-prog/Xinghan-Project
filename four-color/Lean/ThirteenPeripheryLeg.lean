import ThirteenPeripheryBack

/-! 固定三条路后才重组闭走。每条路的两次读数互为相反数，且避开其他外邻点。 -/

namespace Xinghan.Joint.Periphery

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

structure leg (G : Graph V) (S : V → Prop) (z a : V) (A B : List (Edge V)) : Prop where
  there : Travel G.edge z a A
  back : Travel G.edge a z B
  eq : ∀ i j, flow B i j = -flow A i j
  clean : ∀ b, beside G S b → a ≠ b → avoids A (extra S b) ∧ avoids B (extra S b)

theorem contact.choose (m : contact G S z a) : ∃ A B, leg G S z a A B := by
  obtain ⟨k,u,p,h⟩ := m
  let T := fun i => deep G S i ∨ i = a
  have r : Walk G.edge T z a :=
    .step (Fixed.stay_inside p fun _ w => .inl w.ends) (.inl h) (.inr rfl)
  obtain ⟨A,y,l⟩ := from_walk r
  obtain ⟨B,e,t,d⟩ := turn_back y l
  refine ⟨_,_,y,e,d,?_⟩
  intro b w f
  have no (i) (g : T i) : ¬extra S b i := by
    rcases g with g|rfl
    · exact fun q => q.elim g.1 fun l => g.2 (l.symm ▸ w)
    exact fun q => q.elim k.1 f
  exact ⟨l.avoid no,t.avoid no⟩

theorem leg.arc (t : lastRegion G s x P S) (u : leg G S z a A B) (v : leg G S z b C D)
    (m : Travel G.edge a b E) (l : avoids E S) (k : beside G S c)
    (n : a ≠ c) (r : b ≠ c) (o : c ∉ nodes E) : P (A ++ E ++ D) := by
  apply t.next _ k _ _ ((u.there.join m).join v.back)
  exact avoids_add.mpr ⟨avoids_add.mpr ⟨(u.clean _ k n).1,
    fun i h e => e.elim (l _ h) fun g => o (g ▸ h)⟩,(v.clean _ k r).2⟩

end Xinghan.Joint.Periphery
