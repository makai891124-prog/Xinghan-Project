import FifteenOriginMotion

/-!
多条记录可在任一同名地点拼接，也能倒读。每一条拼出的闭路都回零，当且仅当存在一张共同的整数坐标表。允许重边和未访问地点。
-/
namespace Xinghan.Marked.Moving

open Compass

variable {S : Type} {i j k : S} {d e : Int} {D : S → S → Int → Prop}

inductive Stitch (D : S → S → Int → Prop) : S → S → Int → Prop
  | empty (i : S) : Stitch D i i 0
  | hop {i j : S} {d : Int} : D i j d → Stitch D i j d
  | rev {i j : S} {d : Int} : Stitch D i j d → Stitch D j i (-d)
  | join {i j k : S} {d e : Int} :
      Stitch D i j d → Stitch D j k e → Stitch D i k (d+e)

def Coords (D : S → S → Int → Prop) (x : S → Int) :=
  ∀ i j d, D i j d → x j - x i = d

def ExactRoutes (D : S → S → Int → Prop) :=
  ∀ i d, Stitch D i i d → d=0

theorem displacement {x : S → Int} (s : Coords D x) (r : Stitch D i j d) :
    x j - x i = d := by
  induction r with
  | empty => omega
  | hop u => exact s _ _ _ u
  | rev _ ih => omega
  | join _ _ ih kt => omega

theorem paths_equal (h : ExactRoutes D) (r : Stitch D i j d) (t : Stitch D i j e) :
    d=e := by
  have q := h _ _ (r.join t.rev); omega

def ConnectedBy (D : S → S → Int → Prop) (i j : S) := ∃ d, Stitch D i j d

theorem reached (r : Stitch D i j d) :
    ConnectedBy D i = ConnectedBy D j := by
  funext k
  exact propext ⟨fun ⟨_,p⟩ => ⟨_,r.rev.join p⟩,fun ⟨_,p⟩ => ⟨_,r.join p⟩⟩

theorem has_ref (D : S → S → Int → Prop) (i : S) :
    ∃ j, ConnectedBy D i j := ⟨i,0,.empty _⟩

noncomputable def startOf (D : S → S → Int → Prop) (i : S) :=
  Classical.choose (has_ref D i)

theorem same_ref (r : Stitch D i j d) : startOf D i = startOf D j :=
  coherent (reached r) (has_ref D i) (has_ref D j)

theorem from_ref (D : S → S → Int → Prop) (i : S) :
    ∃ d, Stitch D (startOf D i) i d := by
  obtain ⟨d,p⟩ : ConnectedBy D i (startOf D i) := Classical.choose_spec (has_ref D i)
  exact ⟨_,p.rev⟩

noncomputable def place (D : S → S → Int → Prop) (i : S) :=
  Classical.choose (from_ref D i)

theorem placed (D : S → S → Int → Prop) (i : S) :
    Stitch D (startOf D i) i (place D i) := Classical.choose_spec (from_ref D i)

theorem place_all (h : ExactRoutes D) : Coords D (place D) := by
  intro a b u z
  have p := placed D a
  rw [same_ref (.hop z)] at p
  have q := paths_equal h (p.join (.hop z)) (placed D b)
  omega

theorem one_space : (∃ x, Coords D x) ↔ ExactRoutes D := by
  refine ⟨?_,fun h => ⟨_,place_all h⟩⟩
  rintro ⟨x,z⟩ a u p
  have v := displacement z p
  omega

end Xinghan.Marked.Moving
