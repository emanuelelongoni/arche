import Arche.Lessons.Astra.AbelianSmithNormalForm2.Conclusions
import Arche.Lessons.Astra.AbelianSmithNormalForm2.Smith
import Arche.Lessons.Astra.AbelianSmithNormalForm2.Extremal

namespace Arche.Lessons.Astra.AbelianSmithNormalForm2.Bases

theorem byMinimum : (type_of% (@Extremal.certificate)) ∧ (type_of% (@Conclusions.independent)) :=
  ⟨@Extremal.certificate,@Conclusions.independent⟩

theorem byMatrix : (type_of% (@Smith.certificate)) ∧ (type_of% (@Conclusions.independent)) :=
  ⟨@Smith.certificate,@Conclusions.independent⟩

end Arche.Lessons.Astra.AbelianSmithNormalForm2.Bases
