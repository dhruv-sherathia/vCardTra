import csv
import tempfile
import unittest
from pathlib import Path

from vCardTra import convert


class CsvExportTest(unittest.TestCase):
    def test_one_record_per_contact_with_embedded_newlines(self):
        with tempfile.TemporaryDirectory() as folder:
            source = Path(folder) / 'contacts.vcf'
            target = Path(folder) / 'contacts.csv'
            source.write_text(
                "BEGIN:VCARD\nVERSION:3.0\nFN:Alex\nNOTE:One\\nTwo\nEND:VCARD\n"
                "BEGIN:VCARD\nVERSION:3.0\nFN:Sam\nEND:VCARD\n",
                encoding='utf-8',
            )
            convert([str(source)], str(target), output_format='csv', quiet=True)
            self.assertNotIn(b'\r\r\n', target.read_bytes())
            with target.open(encoding='utf-8', newline='') as stream:
                header, first, second = csv.reader(stream)
            self.assertEqual(first[header.index('Notes')], 'One\nTwo')
            self.assertEqual(second[header.index('Name')], 'Sam')
