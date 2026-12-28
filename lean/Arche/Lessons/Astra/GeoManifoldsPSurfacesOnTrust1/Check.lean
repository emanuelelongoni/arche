import Mathlib
namespace Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Check
open MeasureTheory Set Real Filter Topology
noncomputable section

open scoped Manifold ContDiff
#check contMDiffAt_subtype_iff
#check ContMDiff.subtype_mk
#check ContMDiff.subtypeMk
#check ContMDiff.codRestrict
#check contMDiffOn_chart
#check contMDiffOn_chart_symm
#check ContDiffAt.contMDiffAt
#check OpenPartialHomeomorph.isOpen_image_of_subset_source
#check isOpen_sInter
#print Diffeomorph
#check TopologicalSpace.Opens.contMDiff_iff
#check ContMDiffAt.comp

end
end Arche.Lessons.Astra.GeoManifoldsPSurfacesOnTrust1.Check
