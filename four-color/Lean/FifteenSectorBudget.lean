import FifteenSectorOrigin

/-!
球面总亏格、薄行秩与标记的奇偶要求。Counts.parts 只计本组选出的双色曲面连通分量。
-/
namespace Xinghan.Marked.Sector

/-- q counts thin factors with multiplicity; r counts independent thin rows. -/
structure Counts where
  disks : Nat
  free : Nat
  q : Nat
  r : Nat
  parts : Nat
  half : Int

def accounted (s : Counts) :=
  s.free=s.parts+s.r ∧ 2*s.half=(s.disks:Int)-s.q ∧ s.half≤s.parts

theorem excess {s} (m : accounted s) :
    2*((s.parts:Int)-s.half) =
      2*(s.free:Int)-s.disks+s.q-2*s.r := by
  unfold accounted at m;omega

theorem spherical_iff {s} (m : accounted s) :
    s.half=(s.parts:Int) ↔ (s.q:Int)-2*s.r=(s.disks:Int)-2*s.free := by
  have := excess m;omega

theorem double_iff {s} (m : accounted s) {q}
    (d : s.disks=2*s.free) (v : s.q=2*q) :
    s.half=(s.parts:Int) ↔ q=s.r := by
  rw [spherical_iff m];omega

/-- For one component, u,v count the entries of its two colors
    in the factor list; a,b are the corresponding numbers of dots. -/
structure Block where
  u : Nat
  v : Nat
  a : Nat
  b : Nat

def Block.gain (x : Block) :=
  (x.a:Int)-x.b+((x.u:Int)-x.v)/2

def Block.request (x : Block) : Nat :=
  (1+(x.u+x.v)/2+x.v)%2

theorem request_iff (x : Block) (e : (x.u+x.v)%2=0) :
    x.gain%2=1 ↔ (x.a+x.b)%2=x.request := by
  unfold Block.gain Block.request;omega

theorem double_request (x : Block) {u v}
    (a : x.u=2*u) (b : x.v=2*v) :
    x.gain%2=1 ↔ (x.a+x.b)%2=(1+u+v)%2 := by
  rw [request_iff x (by omega)];unfold Block.request;omega

theorem reduced_parity (x : Block) (e : (x.u+x.v)%2=0) {z}
    (h : z=x.v%2) :
    x.gain%2=1 ↔ (x.a+x.b)%2=(1+(x.u+x.v)/2+z)%2 := by
  rw [request_iff x e];unfold Block.request;omega


structure Packet where
  info : Counts
  off : Nat
  bias : Int
  blocks : List Block

def Packet.row (p : Packet) : Row :=
  ⟨p.info.half,p.off,p.bias,p.blocks.map Block.gain⟩

def Packet.regular (p : Packet) :=
  accounted p.info ∧ p.blocks.length=p.info.parts ∧ ∀ x ∈ p.blocks, (x.u+x.v)%2=0

def Packet.pass (p : Packet) : Bool :=
  decide (p.off=0) &&
  decide ((p.info.q:Int)-2*p.info.r=(p.info.disks:Int)-2*p.info.free) &&
  p.blocks.all fun x => decide ((x.a+x.b)%2=x.request)

theorem packet_correct (p : Packet) (h : p.regular) :
    p.row.keep=p.pass := by
  obtain ⟨a,n,o⟩ := h
  apply Bool.eq_iff_iff.mpr
  rw [keep_iff]
  simp only [Packet.row,Packet.pass,List.length_map,n,spherical_iff a,
    List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,and_assoc,List.forall_mem_map]
  constructor
  · exact fun ⟨b,c,d⟩ => ⟨b,c,fun x v => (request_iff _ (o x v)).mp (d _ v)⟩
  exact fun ⟨b,c,d⟩ => ⟨b,c,fun x v => (request_iff _ (o x v)).mpr (d _ v)⟩

theorem packets_correct (t : List Packet) (h : ∀ p ∈ t, p.regular) :
    parity Row.keep (t.map Packet.row)=parity Packet.pass t := by
  induction t with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons,parity,parity,packet_correct _ (h _ (by simp)),
      ih (fun v u => h v (by simp [u]))]

theorem origin_test {t : List Packet} {p q : Nat} {z : Bool}
    (h : ∀ r ∈ t, r.regular ∧ r.row.ready p q)
    (a : cleared (t.map Packet.row) p q z) :
    z=parity Packet.pass t := by
  rw [← packets_correct _ (fun r v => (h r v).1)]
  apply origin _ a
  intro r e
  obtain ⟨s,d,rfl⟩ := List.mem_map.mp e
  exact (h s d).2

end Xinghan.Marked.Sector
